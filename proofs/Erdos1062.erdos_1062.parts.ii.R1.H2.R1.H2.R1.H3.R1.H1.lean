import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Proof of OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1.H1 (Erdős Problem 1062, Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

/-
# Limiting Density Formula (Theorem 1.2) for Erdős Problem 1062 (Part ii)

Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from `Erdos1062/Ws43/Erdos1062Grid.lean` (lines 48-77 and 2146-4127) in
`miraleung/formal-conjectures-proofs/erdos-1062` (ported from Lean v4.35.0-rc2 to v4.33.1;
module/public/expose syntax and unused `Erdos1062LowerBridge2` import removed; equivalence
between the real-interval formula `U` and the pure `Nat.log` formula in `H1` included).

Formalization of Section 5 of Kruer-Kohlmeyer (hexagon:2611.00774v1):
`U(n) / n → c` where `180 * c = 32 + Σ₄ + Σ₃`.
-/

open Filter
open scoped Topology

namespace Erdos1062Grid

/-- The `4`-adic factor of `E`. -/
def E4 : Set ℝ := ⋃ j : ℕ, Set.Ico (2 * (4 : ℝ) ^ j) ((4 : ℝ) ^ (j + 1))

/-- The `3`-adic factor of `E`. -/
def E3 : Set ℝ := ⋃ b : ℕ, Set.Ico (2 * (3 : ℝ) ^ b) ((3 : ℝ) ^ (b + 1))

/-- The set `E` of Section 1.1. -/
def E : Set ℝ := E4 ∩ E3

/-- The `3`-adic factor of `B`. -/
def B3 : Set ℝ := ⋃ b : ℕ, Set.Ico (10 * (3 : ℝ) ^ b) (12 * (3 : ℝ) ^ b)

/-- The `4`-adic factor of `B`. -/
def B4 : Set ℝ := ⋃ j : ℕ, Set.Ico ((4 : ℝ) ^ j) (5 / 4 * (4 : ℝ) ^ j)

/-- The set `B` of Section 1.1. -/
def B : Set ℝ := B3 ∩ B4

/-- The largest size of a fork-free subset of `{2^a * 3^b ≤ x}`. -/
noncomputable def R (x : ℝ) : ℕ :=
  open scoped Classical in
  if x < 1 then 0
  else 1 + ⌊Real.logb 4 x⌋₊ + ⌊Real.logb 3 x⌋₊ + if x ∈ E then 1 else 0

/-- The upper bound sum `U(n)` from Theorem 1.1. -/
noncomputable def U (n : ℕ) : ℕ :=
  open scoped Classical in
  ∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
    (R ((n : ℝ) / m) - if (n : ℝ) / m ∈ B then 1 else 0)


/- ### Section 5: The density `c` and the coefficient series (Theorem 1.2) -/

/-- Mantissa `[x]_b = x / b ^ ⌊log_b x⌋ ∈ [1, b)` for `x > 0` and `b > 1`. -/
noncomputable def mantissa (b x : ℝ) : ℝ := x / b ^ ⌊Real.logb b x⌋

/-- The step function `φ` on `[1, 3)` from Table 1. -/
noncomputable def φ (t : ℝ) : ℝ :=
  30 * (if t < 3 / 2 then 1 else 0) - 60 * (if 2 ≤ t then 1 else 0) -
  60 * (if 10 / 9 ≤ t ∧ t < 4 / 3 then 1 else 0) +
  48 * (if t < 16 / 15 ∨ 8 / 3 ≤ t then 1 else 0)

/-- The step function `ψ` on `[1, 4)` from Table 1. -/
noncomputable def ψ (s : ℝ) : ℝ :=
  30 * (if s < 2 then 1 else 0) - 60 * (if 2 ≤ s then 1 else 0) -
  6 * (if 8 / 5 ≤ s ∧ s < 2 then 1 else 0) +
  5 * (if 4 / 3 ≤ s ∧ s < 5 / 3 then 1 else 0)

/-- The limiting density `c` of `U(n) / n`. -/
noncomputable def c : ℝ :=
  (32 + ∑' k : ℕ, φ (mantissa 3 ((4 : ℝ) ^ k)) * (4 : ℝ) ^ (-(k : ℤ)) +
    ∑' k : ℕ, ψ (mantissa 4 ((3 : ℝ) ^ k)) * (3 : ℝ) ^ (-(k : ℤ))) / 180

theorem c_formula :
    180 * c = 32 + ∑' k : ℕ, φ (mantissa 3 ((4 : ℝ) ^ k)) * (4 : ℝ) ^ (-(k : ℤ)) +
      ∑' k : ℕ, ψ (mantissa 4 ((3 : ℝ) ^ k)) * (3 : ℝ) ^ (-(k : ℤ)) := by
  unfold c; ring

lemma mantissa_pow_bounds {b : ℝ} (hb : 1 < b) (x : ℝ) (hx : 1 ≤ x) :
    let m := ⌊Real.logb b x⌋₊
    b ^ m ≤ x ∧ x < b ^ (m + 1) ∧ mantissa b x = x / b ^ m := by
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.logb b x := Real.logb_nonneg hb hx
  have hm_eq : ⌊Real.logb b x⌋ = (⌊Real.logb b x⌋₊ : ℤ) :=
    (Int.natCast_floor_eq_floor hlog0).symm
  have h1 : b ^ ⌊Real.logb b x⌋₊ ≤ x := by
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le hb hx0]
    exact Nat.floor_le hlog0
  have h2 : x < b ^ (⌊Real.logb b x⌋₊ + 1) := by
    rw [← Real.rpow_natCast b (⌊Real.logb b x⌋₊ + 1), ← Real.logb_lt_iff_lt_rpow hb hx0]
    push_cast
    exact Nat.lt_floor_add_one _
  refine ⟨h1, h2, ?_⟩
  unfold mantissa
  rw [hm_eq, zpow_natCast]

lemma mem_E3_two_pow4 (k : ℕ) :
    2 * (4 : ℝ) ^ k ∈ E3 ↔ mantissa 3 ((4 : ℝ) ^ k) < 3 / 2 := by
  have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 3) ((4 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 3 ((4 : ℝ) ^ k)⌋₊
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  rw [hm_eq, div_lt_iff₀ h3pos]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, hb1, hb2⟩
    by_cases hbm : b ≤ m
    · have hbm' : b = m := by
        by_contra hne
        have hlt : b + 1 ≤ m := by omega
        have hp : (3 : ℝ) ^ (b + 1) ≤ (3 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        linarith
      subst hbm'
      rw [pow_succ] at hb2
      linarith
    · have hlt : m + 1 ≤ b := by omega
      have hp : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ b := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      linarith
  · intro hlt
    refine Set.mem_iUnion.mpr ⟨m, ?_, ?_⟩
    · linarith
    · rw [pow_succ]; linarith

lemma mem_E3_pow4 (k : ℕ) :
    (4 : ℝ) ^ k ∈ E3 ↔ 2 ≤ mantissa 3 ((4 : ℝ) ^ k) := by
  have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 3) ((4 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 3 ((4 : ℝ) ^ k)⌋₊
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  rw [hm_eq, le_div_iff₀ h3pos]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, hb1, hb2⟩
    by_cases hbm : b ≤ m
    · have hbm' : b = m := by
        by_contra hne
        have hlt : b + 1 ≤ m := by omega
        have hp : (3 : ℝ) ^ (b + 1) ≤ (3 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        linarith
      subst hbm'; exact hb1
    · have hlt : m + 1 ≤ b := by omega
      have hp : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ b := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      linarith
  · intro hle
    refine Set.mem_iUnion.mpr ⟨m, hle, h2⟩

lemma mem_B3_pow4 (k : ℕ) :
    (4 : ℝ) ^ k ∈ B3 ↔ 10 / 9 ≤ mantissa 3 ((4 : ℝ) ^ k) ∧
      mantissa 3 ((4 : ℝ) ^ k) < 4 / 3 := by
  have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 3) ((4 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 3 ((4 : ℝ) ^ k)⌋₊
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  rw [hm_eq, le_div_iff₀ h3pos, div_lt_iff₀ h3pos]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, hb1, hb2⟩
    have hbm : m = b + 2 := by
      have hlo : (3 : ℝ) ^ (b + 2) ≤ (4 : ℝ) ^ k := by
        rw [pow_add]
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        norm_num
        linarith
      have hhi : (4 : ℝ) ^ k < (3 : ℝ) ^ (b + 3) := by
        rw [pow_add]
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        norm_num
        linarith
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ (b + 2) := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        linarith
      · have hp : (3 : ℝ) ^ (b + 3) ≤ (3 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hgt
        linarith
    rw [hbm, pow_add]
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with hm0 | hm1'
      · have hk0 : (4 : ℝ) ^ k < 3 := by simpa [hm0] using h2
        have h4k : k = 0 := by
          by_contra hk0'
          have : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
            calc (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
              _ ≤ (4 : ℝ) ^ k := by
                norm_cast; exact Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hk0')
          linarith
        subst h4k; norm_num [hm0] at hlo
      · have hk1 : (4 : ℝ) ^ k < 9 := by
          have : (3 : ℝ) ^ (m + 1) = 9 := by rw [hm1']; norm_num
          linarith
        have h4k : k ≤ 1 := by
          by_contra hk2
          have : (16 : ℝ) ≤ (4 : ℝ) ^ k := by
            calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
              _ ≤ (4 : ℝ) ^ k := by
                norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          linarith
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4k with hk0 | hk1'
        · subst hk0; norm_num [hm1'] at h1
        · subst hk1'; norm_num [hm1'] at hhi
    refine Set.mem_iUnion.mpr ⟨m - 2, ?_, ?_⟩
    · have heq : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
        calc (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2 + 2) := by rw [Nat.sub_add_cancel hm2]
          _ = 9 * (3 : ℝ) ^ (m - 2) := by rw [pow_add]; ring
      linarith
    · have heq : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
        calc (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2 + 2) := by rw [Nat.sub_add_cancel hm2]
          _ = 9 * (3 : ℝ) ^ (m - 2) := by rw [pow_add]; ring
      linarith

lemma mem_B3_five_fourths_pow4 {k : ℕ} (hk : 1 ≤ k) :
    5 / 4 * (4 : ℝ) ^ k ∈ B3 ↔ mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨
      8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k) := by
  have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 3) ((4 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 3 ((4 : ℝ) ^ k)⌋₊
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hm1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    have : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
        _ ≤ (4 : ℝ) ^ k := by norm_cast; exact Nat.pow_le_pow_right (by norm_num) hk
    have : (3 : ℝ) ^ (m + 1) = 3 := by rw [hm0]; norm_num
    linarith
  rw [hm_eq, div_lt_iff₀ h3pos, le_div_iff₀ h3pos]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, hb1, hb2⟩
    have h4lo : 8 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ k := by linarith
    have h4hi : (4 : ℝ) ^ k < 48 / 5 * (3 : ℝ) ^ b := by linarith
    by_cases hbm : m ≤ b + 1
    · have hbm' : m = b + 1 := by
        by_contra hne
        have hlt : m + 1 ≤ b + 1 := by omega
        have hp : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ (b + 1) := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        rw [pow_succ] at hp
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        exfalso
        have hp' : (3 : ℝ) ^ (m + 1) ≤ 3 * (3 : ℝ) ^ b := by
          calc (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ (b + 1) := by
                norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
            _ = 3 * (3 : ℝ) ^ b := by rw [pow_succ]; ring
        linarith
      right; rw [hbm', pow_succ]; linarith
    · have hbm' : m = b + 2 := by
        by_contra hne
        have hlt : b + 3 ≤ m := by omega
        have hp : (3 : ℝ) ^ (b + 3) ≤ (3 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        rw [pow_add] at hp
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        norm_num at hp; linarith
      left; rw [hbm', pow_add]; norm_num at *; linarith
  · rintro (hlt | hle)
    · have hm2 : 2 ≤ m := by
        by_contra hm_lt
        have hm_eq1 : m = 1 := by omega
        have h4k_le : (4 : ℝ) ^ k < 16 / 5 := by
          have : (3 : ℝ) ^ m = 3 := by rw [hm_eq1]; norm_num
          linarith
        have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
          calc (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
            _ ≤ (4 : ℝ) ^ k := by norm_cast; exact Nat.pow_le_pow_right (by norm_num) hk
        linarith
      refine Set.mem_iUnion.mpr ⟨m - 2, ?_, ?_⟩
      · have heq : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
          calc (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2 + 2) := by rw [Nat.sub_add_cancel hm2]
            _ = 9 * (3 : ℝ) ^ (m - 2) := by rw [pow_add]; ring
        linarith
      · have heq : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
          calc (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2 + 2) := by rw [Nat.sub_add_cancel hm2]
            _ = 9 * (3 : ℝ) ^ (m - 2) := by rw [pow_add]; ring
        linarith
    · refine Set.mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
      · have heq : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
          calc (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 1 + 1) := by rw [Nat.sub_add_cancel hm1]
            _ = 3 * (3 : ℝ) ^ (m - 1) := by rw [pow_succ]; ring
        linarith
      · have heq : (3 : ℝ) ^ (m + 1) = 9 * (3 : ℝ) ^ (m - 1) := by
          calc (3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ (m - 1 + 2) := by congr 1; omega
            _ = 9 * (3 : ℝ) ^ (m - 1) := by rw [pow_add]; ring
        linarith

lemma mem_E4_two_pow3 (k : ℕ) :
    2 * (3 : ℝ) ^ k ∈ E4 ↔ mantissa 4 ((3 : ℝ) ^ k) < 2 := by
  have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 4) ((3 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 4 ((3 : ℝ) ^ k)⌋₊
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [hm_eq, div_lt_iff₀ h4pos]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj1, hj2⟩
    by_cases hjm : j ≤ m
    · have hjm' : j = m := by
        by_contra hne
        have hlt : j + 1 ≤ m := by omega
        have hp : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        linarith
      subst hjm'; rw [pow_succ] at hj2; linarith
    · have hlt : m + 1 ≤ j := by omega
      have hp : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ j := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      linarith
  · intro hlt
    refine Set.mem_iUnion.mpr ⟨m, ?_, ?_⟩
    · linarith
    · rw [pow_succ]; linarith

lemma mem_E4_pow3 (k : ℕ) :
    (3 : ℝ) ^ k ∈ E4 ↔ 2 ≤ mantissa 4 ((3 : ℝ) ^ k) := by
  have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 4) ((3 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 4 ((3 : ℝ) ^ k)⌋₊
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [hm_eq, le_div_iff₀ h4pos]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj1, hj2⟩
    by_cases hjm : j ≤ m
    · have hjm' : j = m := by
        by_contra hne
        have hlt : j + 1 ≤ m := by omega
        have hp : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ m := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
        linarith
      subst hjm'; exact hj1
    · have hlt : m + 1 ≤ j := by omega
      have hp : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ j := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      linarith
  · intro hle
    exact Set.mem_iUnion.mpr ⟨m, hle, h2⟩

lemma mem_B4_ten_pow3 (k : ℕ) :
    10 * (3 : ℝ) ^ k ∈ B4 ↔ 8 / 5 ≤ mantissa 4 ((3 : ℝ) ^ k) ∧
      mantissa 4 ((3 : ℝ) ^ k) < 2 := by
  have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 4) ((3 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 4 ((3 : ℝ) ^ k)⌋₊
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [hm_eq, le_div_iff₀ h4pos, div_lt_iff₀ h4pos]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj1, hj2⟩
    have hjm : j = m + 2 := by
      have h4j_lo : (4 : ℝ) ^ (m + 1) < (4 : ℝ) ^ j := by
        have : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ]; ring
        linarith
      have h4j_lo_nat : m + 1 < j := by
        by_contra hle
        have hp : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (m + 1) := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
      have h4j_hi : (4 : ℝ) ^ j < (4 : ℝ) ^ (m + 3) := by
        have h64 : (4 : ℝ) ^ (m + 3) = 16 * (4 : ℝ) ^ (m + 1) := by
          rw [pow_add, pow_add]; ring
        linarith
      have hlt : j < m + 3 := by
        by_contra hge
        have hp : (4 : ℝ) ^ (m + 3) ≤ (4 : ℝ) ^ j := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
      omega
    subst hjm
    rw [pow_add] at hj1 hj2
    norm_num at hj1 hj2
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    refine Set.mem_iUnion.mpr ⟨m + 2, ?_, ?_⟩
    · rw [pow_add]; norm_num; linarith
    · rw [pow_add]; norm_num; linarith

lemma mem_B4_twelve_pow3 (k : ℕ) :
    12 * (3 : ℝ) ^ k ∈ B4 ↔ 4 / 3 ≤ mantissa 4 ((3 : ℝ) ^ k) ∧
      mantissa 4 ((3 : ℝ) ^ k) < 5 / 3 := by
  have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨h1, h2, hm_eq⟩ := mantissa_pow_bounds (by norm_num : (1 : ℝ) < 4) ((3 : ℝ) ^ k) hpow1
  set m := ⌊Real.logb 4 ((3 : ℝ) ^ k)⌋₊
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [hm_eq, le_div_iff₀ h4pos, div_lt_iff₀ h4pos]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj1, hj2⟩
    have hjm : j = m + 2 := by
      have h4j_lo : (4 : ℝ) ^ (m + 1) < (4 : ℝ) ^ j := by
        have : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ]; ring
        linarith
      have h4j_lo_nat : m + 1 < j := by
        by_contra hle
        have hp : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (m + 1) := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
      have h4j_hi : (4 : ℝ) ^ j < (4 : ℝ) ^ (m + 3) := by
        have h64 : (4 : ℝ) ^ (m + 3) = 16 * (4 : ℝ) ^ (m + 1) := by
          rw [pow_add, pow_add]; ring
        linarith
      have hlt : j < m + 3 := by
        by_contra hge
        have hp : (4 : ℝ) ^ (m + 3) ≤ (4 : ℝ) ^ j := by
          norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
      omega
    subst hjm
    rw [pow_add] at hj1 hj2
    norm_num at hj1 hj2
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    refine Set.mem_iUnion.mpr ⟨m + 2, ?_, ?_⟩
    · rw [pow_add]; norm_num; linarith
    · rw [pow_add]; norm_num; linarith

/-- Number of positive integers `≤ y` coprime to `6`. -/
noncomputable def N6 (y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter (fun m => Nat.Coprime m 6)).card

lemma N6_zero_of_lt_one {y : ℝ} (hy : y < 1) : N6 y = 0 := by
  unfold N6
  have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy
  rw [hfl]
  simp

lemma N6_le_self {y : ℝ} (hy : 0 ≤ y) : (N6 y : ℝ) ≤ y := by
  unfold N6
  have h1 : ((Finset.Icc 1 ⌊y⌋₊).filter (fun m => Nat.Coprime m 6)).card ≤
      (Finset.Icc 1 ⌊y⌋₊).card := Finset.card_filter_le _ _
  have h2 : (Finset.Icc 1 ⌊y⌋₊).card = ⌊y⌋₊ := by simp
  have h3 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have h12 : ((Finset.Icc 1 ⌊y⌋₊).filter (fun m => Nat.Coprime m 6)).card ≤ ⌊y⌋₊ := by omega
  have h12r : (((Finset.Icc 1 ⌊y⌋₊).filter (fun m => Nat.Coprime m 6)).card : ℝ) ≤ ⌊y⌋₊ := by
    exact_mod_cast h12
  linarith

lemma count_coprime6_six_block (q : ℕ) :
    ((Finset.Icc (6 * q + 1) (6 * q + 6)).filter (fun m => Nat.Coprime m 6)).card = 2 := by
  have hset : (Finset.Icc (6 * q + 1) (6 * q + 6)).filter (fun m => Nat.Coprime m 6) =
      {6 * q + 1, 6 * q + 5} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    have hcop_mod : ∀ r, r ≤ 6 → (Nat.Coprime (6 * q + r) 6 ↔ r = 1 ∨ r = 5) := by
      intro r hr
      rw [add_comm, mul_comm 6 q, Nat.coprime_add_mul_right_left]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    constructor
    · rintro ⟨⟨hle1, hle2⟩, hcop⟩
      have hm_eq : m = 6 * q + (m - 6 * q) := by omega
      have hr : m - 6 * q ≤ 6 := by omega
      have hcop' := hcop
      rw [hm_eq] at hcop'
      rcases (hcop_mod (m - 6 * q) hr).mp hcop' with h1 | h5
      · left; omega
      · right; omega
    · rintro (rfl | rfl)
      · refine ⟨⟨by omega, by omega⟩, (hcop_mod 1 (by omega)).mpr (Or.inl rfl)⟩
      · refine ⟨⟨by omega, by omega⟩, (hcop_mod 5 (by omega)).mpr (Or.inr rfl)⟩
  rw [hset, Finset.card_pair (by omega)]

lemma count_coprime6_mul6 (q : ℕ) :
    ((Finset.Icc 1 (6 * q)).filter (fun m => Nat.Coprime m 6)).card = 2 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc 1 (6 * (q + 1)) =
        Finset.Icc 1 (6 * q) ∪ Finset.Icc (6 * q + 1) (6 * q + 6) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (6 * q)) (Finset.Icc (6 * q + 1) (6 * q + 6)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj), ih,
      count_coprime6_six_block q]
    ring

lemma N6_approx {y : ℝ} (hy : 0 ≤ y) : |(N6 y : ℝ) - y / 3| ≤ 2 := by
  set N := ⌊y⌋₊
  set q := N / 6
  have hlo_nat : 2 * q ≤ N6 y := by
    unfold N6
    rw [← count_coprime6_mul6 q]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hhi_nat : N6 y ≤ 2 * (q + 1) := by
    unfold N6
    rw [← count_coprime6_mul6 (q + 1)]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hlo : 2 * (q : ℝ) ≤ (N6 y : ℝ) := by exact_mod_cast hlo_nat
  have hhi : (N6 y : ℝ) ≤ 2 * ((q : ℝ) + 1) := by exact_mod_cast hhi_nat
  have hN_le : (N : ℝ) ≤ y := Nat.floor_le hy
  have hy_lt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have h6q_le : 6 * (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 6
  have hN_lt : (N : ℝ) ≤ 6 * (q : ℝ) + 5 := by
    have : N ≤ 6 * q + 5 := by omega
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

lemma tendsto_N6_div {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun n : ℕ => (N6 ((n : ℝ) / x) : ℝ) / n)
      Filter.atTop (nhds (1 / (3 * x))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨max K 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right K 1) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hK_lt : 2 / ε < n := lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_left K 1) hn)
  have happrox := N6_approx (div_nonneg hn0.le hx.le)
  have hdiff : |(N6 ((n : ℝ) / x) : ℝ) / n - 1 / (3 * x)| =
      |(N6 ((n : ℝ) / x) : ℝ) - ((n : ℝ) / x) / 3| / n := by
    have h1 : (N6 ((n : ℝ) / x) : ℝ) / n - 1 / (3 * x) =
        ((N6 ((n : ℝ) / x) : ℝ) - ((n : ℝ) / x) / 3) / n := by field_simp
    rw [h1, abs_div, abs_of_pos hn0]
  rw [Real.dist_eq, hdiff]
  calc |(N6 ((n : ℝ) / x) : ℝ) - ((n : ℝ) / x) / 3| / n
      ≤ 2 / n := div_le_div_of_nonneg_right happrox hn0.le
    _ < ε := by rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hε] at hK_lt; linarith

lemma card_filter_le_div {n : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    (((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).filter
      (fun (m : ℕ) => x ≤ (n : ℝ) / m)).card = N6 ((n : ℝ) / x) := by
  unfold N6
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hx0 : 0 < x := by linarith
  constructor
  · rintro ⟨⟨⟨hm1, _⟩, hcop⟩, hle⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hle' : (m : ℝ) ≤ (n : ℝ) / x := by
      rw [le_div_iff₀ hx0]
      rw [le_div_iff₀ hm0] at hle
      linarith
    exact ⟨⟨hm1, Nat.le_floor hle'⟩, hcop⟩
  · rintro ⟨⟨hm1, hmfl⟩, hcop⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hle' : (m : ℝ) ≤ (n : ℝ) / x :=
      le_trans (by exact_mod_cast hmfl) (Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hx0.le))
    have hmn : m ≤ n := by
      have : (m : ℝ) ≤ n := by
        calc (m : ℝ) ≤ (n : ℝ) / x := hle'
          _ ≤ (n : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hx
          _ = n := by ring
      exact_mod_cast this
    refine ⟨⟨⟨hm1, hmn⟩, hcop⟩, ?_⟩
    rw [le_div_iff₀ hm0]
    rw [le_div_iff₀ hx0] at hle'
    linarith

lemma sum_filter_const_le_div {n : ℕ} {x : ℝ} (hx : 1 ≤ x) (v : ℝ) :
    ∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
      (if x ≤ (n : ℝ) / m then v else 0) = v * (N6 ((n : ℝ) / x) : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_le_div hx, mul_comm]

lemma sum_floor_logb_eq {n b : ℕ} (hb : 1 < b) :
    ∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
      (⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ : ℝ) =
    ∑ k ∈ Finset.Icc 1 n, (N6 ((n : ℝ) / (b : ℝ) ^ k) : ℝ) := by
  let M := (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)
  have h1 : ∀ m ∈ M, (⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (if (b : ℝ) ^ k ≤ (n : ℝ) / m then (1 : ℝ) else 0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
      rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
    have hbR : (1 : ℝ) < b := by exact_mod_cast hb
    have hnm0 : (0 : ℝ) < (n : ℝ) / m := by linarith
    have hfl_le : ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ ≤ n := by
      have hpow : (b : ℝ) ^ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ ≤ (n : ℝ) / m := by
        rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le hbR hnm0]
        exact Nat.floor_le (Real.logb_nonneg hbR hnm1)
      have h2k : ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ <
          (b : ℝ) ^ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := by
        have h2le : (2 : ℕ) ≤ b := hb
        have hnat : ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ <
            b ^ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := by
          calc ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊
              < 2 ^ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := Nat.lt_two_pow_self
            _ ≤ b ^ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := Nat.pow_le_pow_left h2le _
        exact_mod_cast hnat
      have hle_n : (⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ : ℝ) ≤ n := by
        have : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hm1)
        linarith
      exact_mod_cast hle_n
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 n).filter (fun (k : ℕ) => (b : ℝ) ^ k ≤ (n : ℝ) / m) =
        Finset.Icc 1 ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hiff : (b : ℝ) ^ k ≤ (n : ℝ) / m ↔ k ≤ ⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ := by
        rw [Nat.le_floor_iff (Real.logb_nonneg hbR hnm1),
          Real.le_logb_iff_rpow_le hbR hnm0, Real.rpow_natCast]
      rw [hiff]
      constructor
      · rintro ⟨⟨hk1, _⟩, hkle⟩; exact ⟨hk1, hkle⟩
      · rintro ⟨hk1, hkle⟩; exact ⟨⟨hk1, le_trans hkle hfl_le⟩, hkle⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast le_of_lt hb)
  simpa using sum_filter_const_le_div hb1 1

lemma tendsto_sum_floor_logb_div {b : ℕ} (hb : 1 < b) :
    Filter.Tendsto
      (fun n : ℕ => (∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
        (⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ : ℝ)) / n)
      Filter.atTop (nhds (1 / (3 * ((b : ℝ) - 1)))) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hsum_geom : Summable (fun k : ℕ => if 1 ≤ k then (b : ℝ) ^ (-(k : ℤ)) else 0) := by
    have hs : Summable (fun k : ℕ => ((b : ℝ)⁻¹) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR)
    refine hs.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
    split_ifs
    · rw [zpow_neg, zpow_natCast, inv_pow]
    · positivity
  have hlim : ∀ k : ℕ, Filter.Tendsto
      (fun n : ℕ => if 1 ≤ k then (N6 ((n : ℝ) / (b : ℝ) ^ k) : ℝ) / n else 0)
      Filter.atTop (nhds (if 1 ≤ k then 1 / (3 * (b : ℝ) ^ k) else 0)) := by
    intro k
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      exact tendsto_N6_div (by positivity)
    · simp only [hk, ↓reduceIte, tendsto_const_nhds]
  have hbound : ∀ᶠ (n : ℕ) in Filter.atTop, ∀ k : ℕ,
      ‖if 1 ≤ k then (N6 ((n : ℝ) / (b : ℝ) ^ k) : ℝ) / n else 0‖ ≤
        if 1 ≤ k then (b : ℝ) ^ (-(k : ℤ)) else 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun (n : ℕ) hn k => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    split_ifs with hk
    · rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn0.le)]
      have hle := N6_le_self (div_nonneg hn0.le (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ k))
      calc (N6 ((n : ℝ) / (b : ℝ) ^ k) : ℝ) / n
          ≤ ((n : ℝ) / (b : ℝ) ^ k) / n := div_le_div_of_nonneg_right hle hn0.le
        _ = (b : ℝ) ^ (-(k : ℤ)) := by
            rw [zpow_neg, zpow_natCast]; field_simp
    · simp
  have ht := tendsto_tsum_of_dominated_convergence hsum_geom hlim hbound
  have heq_fn : ∀ᶠ n in Filter.atTop,
      (∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
        (⌊Real.logb (b : ℝ) ((n : ℝ) / m)⌋₊ : ℝ)) / n =
      ∑' k : ℕ, if 1 ≤ k then (N6 ((n : ℝ) / (b : ℝ) ^ k) : ℝ) / n else 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    rw [sum_floor_logb_eq hb, Finset.sum_div]
    symm
    rw [tsum_eq_sum (s := Finset.Icc 1 n)]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [hk1]
    · intro k hk
      by_cases hk1 : 1 ≤ k
      · have hnk : n < k := by
          simp only [Finset.mem_Icc, not_and, not_le] at hk
          exact hk hk1
        have hlt1 : (n : ℝ) / (b : ℝ) ^ k < 1 := by
          rw [div_lt_one (by positivity)]
          have h2k : (k : ℝ) < (b : ℝ) ^ k := by
            have : k < b ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb k)
            exact_mod_cast this
          have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
          linarith
        simp [hk1, N6_zero_of_lt_one hlt1]
      · simp [hk1]
  have hlim_eq : (∑' k : ℕ, if 1 ≤ k then 1 / (3 * (b : ℝ) ^ k) else 0) =
      1 / (3 * ((b : ℝ) - 1)) := by
    have hsplit : (∑' k : ℕ, if 1 ≤ k then 1 / (3 * (b : ℝ) ^ k) else 0) =
        (1 / 3 : ℝ) * ∑' k : ℕ, ((b : ℝ)⁻¹) ^ (k + 1) := by
      have h1 : ∀ k : ℕ, (if 1 ≤ k then 1 / (3 * (b : ℝ) ^ k) else 0) =
          (1 / 3 : ℝ) * (if 1 ≤ k then ((b : ℝ)⁻¹) ^ k else 0) := by
        intro k; split_ifs
        · rw [inv_pow]; ring
        · ring
      simp_rw [h1, tsum_mul_left]
      congr 1
      have hs : Summable (fun k : ℕ => ((b : ℝ)⁻¹) ^ k) :=
        summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR)
      have hs' : Summable (fun k : ℕ => if 1 ≤ k then ((b : ℝ)⁻¹) ^ k else 0) :=
        hs.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs; exact le_rfl; positivity)
      rw [Summable.tsum_eq_zero_add hs']
      simp
    rw [hsplit]
    have hgeom : ∑' k : ℕ, ((b : ℝ)⁻¹) ^ (k + 1) = (b : ℝ)⁻¹ * (1 - (b : ℝ)⁻¹)⁻¹ := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR)]
    rw [hgeom]
    have hb0 : (b : ℝ) ≠ 0 := by linarith
    have hb1' : (b : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [← hlim_eq]
  exact ht.congr' (heq_fn.mono fun _ h => h.symm)

lemma indicator_inter_intervals {u v w z t : ℝ}
    (huv : u < v) (hwz : w < z) (hvz : v ≠ z) (huz : u ≠ z) (hvw : v ≠ w) :
    (if u ≤ t ∧ t < v ∧ w ≤ t ∧ t < z then (1 : ℝ) else 0) =
      (if u ≤ t then (if w ≤ u ∧ u < z then 1 else 0) else 0) -
      (if v ≤ t then (if w ≤ v ∧ v < z then 1 else 0) else 0) +
      (if w ≤ t then (if u ≤ w ∧ w < v then 1 else 0) else 0) -
      (if z ≤ t then (if u ≤ z ∧ z < v then 1 else 0) else 0) -
      (if u = w ∧ u ≤ t then 1 else 0) := by
  by_cases htu : u ≤ t <;> by_cases htv : v ≤ t <;>
    by_cases htw : w ≤ t <;> by_cases htz : z ≤ t
  all_goals
    try simp only [htu, htv, htw, htz, ↓reduceIte, and_true, and_false, false_and, true_and,
      not_lt_of_ge]
  all_goals
    try (exfalso; linarith)
  all_goals
    by_cases huw : u = w
    · subst huw
      try simp only [↓reduceIte, le_rfl, true_and]
      try simp_rw [ite_and]
      (try split_ifs) <;> first | (norm_num; done) | linarith | (exfalso; exact hvz (by linarith))
    · try simp only [huw, ↓reduceIte]
      try simp_rw [ite_and]
      (try split_ifs) <;> first | (norm_num; done) | linarith | (exfalso; exact huw (by linarith)) |
        (exfalso; exact hvz (by linarith)) | (exfalso; exact huz (by linarith)) |
        (exfalso; exact hvw (by linarith))

open Classical in
lemma E4_ind_eq {t : ℝ} {J : ℕ} (ht1 : 1 ≤ t) (htJ : t < (4 : ℝ) ^ (J + 1)) :
    (if t ∈ E4 then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range (J + 1),
        ((if 2 * (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
          (if (4 : ℝ) ^ (j + 1) ≤ t then 1 else 0)) := by
  have hdisj : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ →
      Disjoint (Set.Ico (2 * (4 : ℝ) ^ j₁) ((4 : ℝ) ^ (j₁ + 1)))
        (Set.Ico (2 * (4 : ℝ) ^ j₂) ((4 : ℝ) ^ (j₂ + 1))) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : (4 : ℝ) ^ (j₁ + 1) ≤ (4 : ℝ) ^ j₂ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      have : (0 : ℝ) < (4 : ℝ) ^ j₂ := by positivity
      linarith [hx1.2, hx2.1]
    · have hp : (4 : ℝ) ^ (j₂ + 1) ≤ (4 : ℝ) ^ j₁ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hgt
      have : (0 : ℝ) < (4 : ℝ) ^ j₁ := by positivity
      linarith [hx2.2, hx1.1]
  have hterm : ∀ j : ℕ,
      (if 2 * (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if (4 : ℝ) ^ (j + 1) ≤ t then 1 else 0) =
      if 2 * (4 : ℝ) ^ j ≤ t ∧ t < (4 : ℝ) ^ (j + 1) then 1 else 0 := by
    intro j
    have hlt : 2 * (4 : ℝ) ^ j < (4 : ℝ) ^ (j + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      linarith
    rw [ite_and]
    split_ifs <;> (try norm_num) <;> linarith
  simp_rw [hterm]
  by_cases htE4 : t ∈ E4
  · rw [if_pos htE4]
    rcases Set.mem_iUnion.mp htE4 with ⟨j₀, hj₀⟩
    have hj₀_lt : j₀ < J + 1 := by
      by_contra hge
      have hp : (4 : ℝ) ^ (J + 1) ≤ (4 : ℝ) ^ j₀ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith [hj₀.1]
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀.1, hj₀.2]
    · intro j _ hne
      have hnot : ¬ (2 * (4 : ℝ) ^ j ≤ t ∧ t < (4 : ℝ) ^ (j + 1)) :=
        fun h => (Set.disjoint_left.mp (hdisj j j₀ hne)) h hj₀
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj₀_lt))
  · rw [if_neg htE4]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hnot : ¬ (2 * (4 : ℝ) ^ j ≤ t ∧ t < (4 : ℝ) ^ (j + 1)) :=
      fun h => htE4 (Set.mem_iUnion.mpr ⟨j, h⟩)
    simp [hnot]

open Classical in
lemma E3_ind_eq {t : ℝ} {B_max : ℕ} (ht1 : 1 ≤ t) (htB : t < (3 : ℝ) ^ (B_max + 1)) :
    (if t ∈ E3 then (1 : ℝ) else 0) =
      ∑ b ∈ Finset.range (B_max + 1),
        ((if 2 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
          (if (3 : ℝ) ^ (b + 1) ≤ t then 1 else 0)) := by
  have hdisj : ∀ b₁ b₂ : ℕ, b₁ ≠ b₂ →
      Disjoint (Set.Ico (2 * (3 : ℝ) ^ b₁) ((3 : ℝ) ^ (b₁ + 1)))
        (Set.Ico (2 * (3 : ℝ) ^ b₂) ((3 : ℝ) ^ (b₂ + 1))) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : (3 : ℝ) ^ (b₁ + 1) ≤ (3 : ℝ) ^ b₂ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      have : (0 : ℝ) < (3 : ℝ) ^ b₂ := by positivity
      linarith [hx1.2, hx2.1]
    · have hp : (3 : ℝ) ^ (b₂ + 1) ≤ (3 : ℝ) ^ b₁ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) hgt
      have : (0 : ℝ) < (3 : ℝ) ^ b₁ := by positivity
      linarith [hx2.2, hx1.1]
  have hterm : ∀ b : ℕ,
      (if 2 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if (3 : ℝ) ^ (b + 1) ≤ t then 1 else 0) =
      if 2 * (3 : ℝ) ^ b ≤ t ∧ t < (3 : ℝ) ^ (b + 1) then 1 else 0 := by
    intro b
    have hlt : 2 * (3 : ℝ) ^ b < (3 : ℝ) ^ (b + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      linarith
    rw [ite_and]
    split_ifs <;> (try norm_num) <;> linarith
  simp_rw [hterm]
  by_cases htE3 : t ∈ E3
  · rw [if_pos htE3]
    rcases Set.mem_iUnion.mp htE3 with ⟨b₀, hb₀⟩
    have hb₀_lt : b₀ < B_max + 1 := by
      by_contra hge
      have hp : (3 : ℝ) ^ (B_max + 1) ≤ (3 : ℝ) ^ b₀ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith [hb₀.1]
    rw [Finset.sum_eq_single b₀]
    · simp [hb₀.1, hb₀.2]
    · intro b _ hne
      have hnot : ¬ (2 * (3 : ℝ) ^ b ≤ t ∧ t < (3 : ℝ) ^ (b + 1)) :=
        fun h => (Set.disjoint_left.mp (hdisj b b₀ hne)) h hb₀
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hb₀_lt))
  · rw [if_neg htE3]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hnot : ¬ (2 * (3 : ℝ) ^ b ≤ t ∧ t < (3 : ℝ) ^ (b + 1)) :=
      fun h => htE3 (Set.mem_iUnion.mpr ⟨b, h⟩)
    simp [hnot]

open Classical in
lemma B3_ind_eq {t : ℝ} {B_max : ℕ} (_ht1 : 1 ≤ t) (htB : t < 10 * (3 : ℝ) ^ B_max) :
    (if t ∈ B3 then (1 : ℝ) else 0) =
      ∑ b ∈ Finset.range B_max,
        ((if 10 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
          (if 12 * (3 : ℝ) ^ b ≤ t then 1 else 0)) := by
  have hdisj : ∀ b₁ b₂ : ℕ, b₁ ≠ b₂ →
      Disjoint (Set.Ico (10 * (3 : ℝ) ^ b₁) (12 * (3 : ℝ) ^ b₁))
        (Set.Ico (10 * (3 : ℝ) ^ b₂) (12 * (3 : ℝ) ^ b₂)) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 3 * (3 : ℝ) ^ b₁ ≤ (3 : ℝ) ^ b₂ := by
        rw [← pow_succ']; norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      have : (0 : ℝ) < (3 : ℝ) ^ b₁ := by positivity
      linarith [hx1.2, hx2.1]
    · have hp : 3 * (3 : ℝ) ^ b₂ ≤ (3 : ℝ) ^ b₁ := by
        rw [← pow_succ']; norm_cast; exact Nat.pow_le_pow_right (by norm_num) hgt
      have : (0 : ℝ) < (3 : ℝ) ^ b₂ := by positivity
      linarith [hx2.2, hx1.1]
  have hterm : ∀ b : ℕ,
      (if 10 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if 12 * (3 : ℝ) ^ b ≤ t then 1 else 0) =
      if 10 * (3 : ℝ) ^ b ≤ t ∧ t < 12 * (3 : ℝ) ^ b then 1 else 0 := by
    intro b
    have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
    rw [ite_and]
    split_ifs <;> linarith
  simp_rw [hterm]
  by_cases htB3 : t ∈ B3
  · rw [if_pos htB3]
    rcases Set.mem_iUnion.mp htB3 with ⟨b₀, hb₀⟩
    have hb₀_lt : b₀ < B_max := by
      by_contra hge
      have hp : (3 : ℝ) ^ B_max ≤ (3 : ℝ) ^ b₀ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith [hb₀.1]
    rw [Finset.sum_eq_single b₀]
    · simp [hb₀.1, hb₀.2]
    · intro b _ hne
      have hnot : ¬ (10 * (3 : ℝ) ^ b ≤ t ∧ t < 12 * (3 : ℝ) ^ b) :=
        fun h => (Set.disjoint_left.mp (hdisj b b₀ hne)) h hb₀
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hb₀_lt))
  · rw [if_neg htB3]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hnot : ¬ (10 * (3 : ℝ) ^ b ≤ t ∧ t < 12 * (3 : ℝ) ^ b) :=
      fun h => htB3 (Set.mem_iUnion.mpr ⟨b, h⟩)
    simp [hnot]

open Classical in
lemma B4_ind_eq {t : ℝ} {J : ℕ} (ht1 : 1 ≤ t) (htJ : t < (4 : ℝ) ^ J) :
    (if t ∈ B4 then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range J,
        ((if (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
          (if 5 / 4 * (4 : ℝ) ^ j ≤ t then 1 else 0)) := by
  have hdisj : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ →
      Disjoint (Set.Ico ((4 : ℝ) ^ j₁) (5 / 4 * (4 : ℝ) ^ j₁))
        (Set.Ico ((4 : ℝ) ^ j₂) (5 / 4 * (4 : ℝ) ^ j₂)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 4 * (4 : ℝ) ^ j₁ ≤ (4 : ℝ) ^ j₂ := by
        rw [← pow_succ']; norm_cast; exact Nat.pow_le_pow_right (by norm_num) hlt
      have : (0 : ℝ) < (4 : ℝ) ^ j₁ := by positivity
      linarith [hx1.2, hx2.1]
    · have hp : 4 * (4 : ℝ) ^ j₂ ≤ (4 : ℝ) ^ j₁ := by
        rw [← pow_succ']; norm_cast; exact Nat.pow_le_pow_right (by norm_num) hgt
      have : (0 : ℝ) < (4 : ℝ) ^ j₂ := by positivity
      linarith [hx2.2, hx1.1]
  have hterm : ∀ j : ℕ,
      (if (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if 5 / 4 * (4 : ℝ) ^ j ≤ t then 1 else 0) =
      if (4 : ℝ) ^ j ≤ t ∧ t < 5 / 4 * (4 : ℝ) ^ j then 1 else 0 := by
    intro j
    have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
    rw [ite_and]
    split_ifs <;> linarith
  simp_rw [hterm]
  by_cases htB4 : t ∈ B4
  · rw [if_pos htB4]
    rcases Set.mem_iUnion.mp htB4 with ⟨j₀, hj₀⟩
    have hj₀_lt : j₀ < J := by
      by_contra hge
      have hp : (4 : ℝ) ^ J ≤ (4 : ℝ) ^ j₀ := by
        norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith [hj₀.1]
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀.1, hj₀.2]
    · intro j _ hne
      have hnot : ¬ ((4 : ℝ) ^ j ≤ t ∧ t < 5 / 4 * (4 : ℝ) ^ j) :=
        fun h => (Set.disjoint_left.mp (hdisj j j₀ hne)) h hj₀
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj₀_lt))
  · rw [if_neg htB4]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hnot : ¬ ((4 : ℝ) ^ j ≤ t ∧ t < 5 / 4 * (4 : ℝ) ^ j) :=
      fun h => htB4 (Set.mem_iUnion.mpr ⟨j, h⟩)
    simp [hnot]

lemma pow4_ne_pow3 (a b : ℕ) (ha : 0 < a ∨ 0 < b) : (4 : ℝ) ^ a ≠ (3 : ℝ) ^ b := by
  intro h
  have hnat : 4 ^ a = 3 ^ b := by exact_mod_cast h
  have hcop : Nat.Coprime (4 ^ a) (3 ^ b) :=
    ((by decide : Nat.Coprime 4 3).pow_left a).pow_right b
  rw [hnat, Nat.coprime_self] at hcop
  rcases ha with ha0 | hb0
  · have : 1 < 4 ^ a := one_lt_pow₀ (by norm_num) (by omega)
    omega
  · have : 1 < 3 ^ b := one_lt_pow₀ (by norm_num) (by omega)
    omega

open Classical in
lemma E_ind_decomp {t : ℝ} {N : ℕ} (ht1 : 1 ≤ t) (ht4 : t < (4 : ℝ) ^ (N + 1))
    (ht3 : t < (3 : ℝ) ^ (N + 1)) :
    (if t ∈ E then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range (N + 1),
        ((if 2 * (4 : ℝ) ^ j ≤ t then (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) else 0) -
          (if (4 : ℝ) ^ (j + 1) ≤ t then (if (4 : ℝ) ^ (j + 1) ∈ E3 then 1 else 0) else 0)) +
      ∑ b ∈ Finset.range (N + 1),
        ((if 2 * (3 : ℝ) ^ b ≤ t then (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) else 0) -
          (if (3 : ℝ) ^ (b + 1) ≤ t then (if (3 : ℝ) ^ (b + 1) ∈ E4 then 1 else 0) else 0)) -
      (if 2 ≤ t then 1 else 0) := by
  classical
  have hmul : (if t ∈ E then (1 : ℝ) else 0) =
      (if t ∈ E4 then (1 : ℝ) else 0) * (if t ∈ E3 then (1 : ℝ) else 0) := by
    by_cases h4 : t ∈ E4 <;> by_cases h3 : t ∈ E3 <;> simp [E, h4, h3]
  rw [hmul, E4_ind_eq ht1 ht4, E3_ind_eq ht1 ht3, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ j b : ℕ,
      ((if 2 * (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if (4 : ℝ) ^ (j + 1) ≤ t then 1 else 0)) *
      ((if 2 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if (3 : ℝ) ^ (b + 1) ≤ t then 1 else 0)) =
      (if 2 * (4 : ℝ) ^ j ≤ t then
        (if 2 * (3 : ℝ) ^ b ≤ 2 * (4 : ℝ) ^ j ∧ 2 * (4 : ℝ) ^ j < (3 : ℝ) ^ (b + 1) then
          (1 : ℝ) else 0) else 0) -
      (if (4 : ℝ) ^ (j + 1) ≤ t then
        (if 2 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ (j + 1) ∧ (4 : ℝ) ^ (j + 1) < (3 : ℝ) ^ (b + 1) then
          1 else 0) else 0) +
      (if 2 * (3 : ℝ) ^ b ≤ t then
        (if 2 * (4 : ℝ) ^ j ≤ 2 * (3 : ℝ) ^ b ∧ 2 * (3 : ℝ) ^ b < (4 : ℝ) ^ (j + 1) then
          1 else 0) else 0) -
      (if (3 : ℝ) ^ (b + 1) ≤ t then
        (if 2 * (4 : ℝ) ^ j ≤ (3 : ℝ) ^ (b + 1) ∧ (3 : ℝ) ^ (b + 1) < (4 : ℝ) ^ (j + 1) then
          1 else 0) else 0) -
      (if 2 * (4 : ℝ) ^ j = 2 * (3 : ℝ) ^ b ∧ 2 * (4 : ℝ) ^ j ≤ t then 1 else 0) := by
    intro j b
    have huv : 2 * (4 : ℝ) ^ j < (4 : ℝ) ^ (j + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      linarith
    have hwz : 2 * (3 : ℝ) ^ b < (3 : ℝ) ^ (b + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      linarith
    have hvz : (4 : ℝ) ^ (j + 1) ≠ (3 : ℝ) ^ (b + 1) := pow4_ne_pow3 (j + 1) (b + 1) (by omega)
    have huz : 2 * (4 : ℝ) ^ j ≠ (3 : ℝ) ^ (b + 1) := by
      intro h
      have hnat : 2 * 4 ^ j = 3 ^ (b + 1) := by exact_mod_cast h
      have h2 : 2 ∣ 3 ^ (b + 1) := ⟨4 ^ j, by linarith⟩
      have hcop : Nat.Coprime 2 (3 ^ (b + 1)) := (by decide : Nat.Coprime 2 3).pow_right _
      have hd := Nat.dvd_gcd (dvd_refl 2) h2
      rw [hcop] at hd
      omega
    have hvw : (4 : ℝ) ^ (j + 1) ≠ 2 * (3 : ℝ) ^ b := by
      intro h
      have hnat : 4 ^ (j + 1) = 2 * 3 ^ b := by exact_mod_cast h
      have h4 : 4 ∣ 2 * 3 ^ b := ⟨4 ^ j, by rw [pow_succ'] at hnat; linarith⟩
      have h2 : 2 ∣ 3 ^ b := by
        rcases h4 with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have hcop : Nat.Coprime 2 (3 ^ b) := (by decide : Nat.Coprime 2 3).pow_right _
      have hd := Nat.dvd_gcd (dvd_refl 2) h2
      rw [hcop] at hd
      omega
    have hprod : ((if 2 * (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if (4 : ℝ) ^ (j + 1) ≤ t then 1 else 0)) *
        ((if 2 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if (3 : ℝ) ^ (b + 1) ≤ t then 1 else 0)) =
        if 2 * (4 : ℝ) ^ j ≤ t ∧ t < (4 : ℝ) ^ (j + 1) ∧
          2 * (3 : ℝ) ^ b ≤ t ∧ t < (3 : ℝ) ^ (b + 1) then 1 else 0 := by
      simp_rw [ite_and]
      split_ifs <;> linarith
    rw [hprod, indicator_inter_intervals huv hwz hvz huz hvw]
  simp_rw [hterm]
  -- Now pull the sums apart and collapse `b` and `j` sums
  have hE3_2 : ∀ j : ℕ, 2 * (4 : ℝ) ^ j < (3 : ℝ) ^ (N + 1) →
      (∑ b ∈ Finset.range (N + 1),
        if 2 * (3 : ℝ) ^ b ≤ 2 * (4 : ℝ) ^ j ∧ 2 * (4 : ℝ) ^ j < (3 : ℝ) ^ (b + 1) then
          (1 : ℝ) else 0) = if 2 * (4 : ℝ) ^ j ∈ E3 then 1 else 0 := by
    intro j hjN
    have h := E3_ind_eq (by have : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith) hjN
    have hterm' : ∀ b : ℕ,
        (if 2 * (3 : ℝ) ^ b ≤ 2 * (4 : ℝ) ^ j then (1 : ℝ) else 0) -
          (if (3 : ℝ) ^ (b + 1) ≤ 2 * (4 : ℝ) ^ j then 1 else 0) =
        if 2 * (3 : ℝ) ^ b ≤ 2 * (4 : ℝ) ^ j ∧ 2 * (4 : ℝ) ^ j < (3 : ℝ) ^ (b +
            1) then 1 else 0 := by
      intro b
      have : 2 * (3 : ℝ) ^ b < (3 : ℝ) ^ (b + 1) := by
        rw [pow_succ]
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        linarith
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h
    exact h.symm
  have hE3_4 : ∀ j : ℕ, (4 : ℝ) ^ (j + 1) < (3 : ℝ) ^ (N + 1) →
      (∑ b ∈ Finset.range (N + 1),
        if 2 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ (j + 1) ∧ (4 : ℝ) ^ (j + 1) < (3 : ℝ) ^ (b + 1) then
          (1 : ℝ) else 0) = if (4 : ℝ) ^ (j + 1) ∈ E3 then 1 else 0 := by
    intro j hjN
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    have h := E3_ind_eq (by linarith) hjN
    have hterm' : ∀ b : ℕ,
        (if 2 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ (j + 1) then (1 : ℝ) else 0) -
          (if (3 : ℝ) ^ (b + 1) ≤ (4 : ℝ) ^ (j + 1) then 1 else 0) =
        if 2 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ (j + 1) ∧ (4 : ℝ) ^ (j + 1) < (3 : ℝ) ^ (b +
            1) then 1 else 0 := by
      intro b
      have : 2 * (3 : ℝ) ^ b < (3 : ℝ) ^ (b + 1) := by
        rw [pow_succ]
        have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        linarith
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h
    exact h.symm
  have hE4_2 : ∀ b : ℕ, 2 * (3 : ℝ) ^ b < (4 : ℝ) ^ (N + 1) →
      (∑ j ∈ Finset.range (N + 1),
        if 2 * (4 : ℝ) ^ j ≤ 2 * (3 : ℝ) ^ b ∧ 2 * (3 : ℝ) ^ b < (4 : ℝ) ^ (j + 1) then
          (1 : ℝ) else 0) = if 2 * (3 : ℝ) ^ b ∈ E4 then 1 else 0 := by
    intro b hbN
    have h := E4_ind_eq (by have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num); linarith) hbN
    have hterm' : ∀ j : ℕ,
        (if 2 * (4 : ℝ) ^ j ≤ 2 * (3 : ℝ) ^ b then (1 : ℝ) else 0) -
          (if (4 : ℝ) ^ (j + 1) ≤ 2 * (3 : ℝ) ^ b then 1 else 0) =
        if 2 * (4 : ℝ) ^ j ≤ 2 * (3 : ℝ) ^ b ∧ 2 * (3 : ℝ) ^ b < (4 : ℝ) ^ (j +
            1) then 1 else 0 := by
      intro j
      have : 2 * (4 : ℝ) ^ j < (4 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
        linarith
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h
    exact h.symm
  have hE4_3 : ∀ b : ℕ, (3 : ℝ) ^ (b + 1) < (4 : ℝ) ^ (N + 1) →
      (∑ j ∈ Finset.range (N + 1),
        if 2 * (4 : ℝ) ^ j ≤ (3 : ℝ) ^ (b + 1) ∧ (3 : ℝ) ^ (b + 1) < (4 : ℝ) ^ (j + 1) then
          (1 : ℝ) else 0) = if (3 : ℝ) ^ (b + 1) ∈ E4 then 1 else 0 := by
    intro b hbN
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (b + 1) := one_le_pow₀ (by norm_num)
    have h := E4_ind_eq (by linarith) hbN
    have hterm' : ∀ j : ℕ,
        (if 2 * (4 : ℝ) ^ j ≤ (3 : ℝ) ^ (b + 1) then (1 : ℝ) else 0) -
          (if (4 : ℝ) ^ (j + 1) ≤ (3 : ℝ) ^ (b + 1) then 1 else 0) =
        if 2 * (4 : ℝ) ^ j ≤ (3 : ℝ) ^ (b + 1) ∧ (3 : ℝ) ^ (b + 1) < (4 : ℝ) ^ (j +
            1) then 1 else 0 := by
      intro j
      have : 2 * (4 : ℝ) ^ j < (4 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
        linarith
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h
    exact h.symm
  have hdiag : ∑ j ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (if 2 * (4 : ℝ) ^ j = 2 * (3 : ℝ) ^ b ∧ 2 * (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) =
      if 2 ≤ t then 1 else 0 := by
    have heq0 : ∀ j b : ℕ, 2 * (4 : ℝ) ^ j = 2 * (3 : ℝ) ^ b ↔ j = 0 ∧ b = 0 := by
      intro j b
      constructor
      · intro h
        have h43 : (4 : ℝ) ^ j = (3 : ℝ) ^ b := by linarith
        by_contra hne
        have hne' : 0 < j ∨ 0 < b := by omega
        exact pow4_ne_pow3 j b hne' h43
      · rintro ⟨rfl, rfl⟩; norm_num
    simp_rw [heq0]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0; simp [hb0]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
    · intro j _ hj0
      apply Finset.sum_eq_zero
      intro b _
      simp [hj0]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hdiag]
  have hS1 : ∑ j ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (if 2 * (4 : ℝ) ^ j ≤ t then
        (if 2 * (3 : ℝ) ^ b ≤ 2 * (4 : ℝ) ^ j ∧ 2 * (4 : ℝ) ^ j < (3 : ℝ) ^ (b + 1) then
          (1 : ℝ) else 0) else 0) =
      ∑ j ∈ Finset.range (N + 1),
        (if 2 * (4 : ℝ) ^ j ≤ t then (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 2 * (4 : ℝ) ^ j ≤ t
    · simp only [hj, ↓reduceIte]
      exact hE3_2 j (lt_of_le_of_lt hj ht3)
    · simp [hj]
  have hS2 : ∑ j ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (if (4 : ℝ) ^ (j + 1) ≤ t then
        (if 2 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ (j + 1) ∧ (4 : ℝ) ^ (j + 1) < (3 : ℝ) ^ (b + 1) then
          (1 : ℝ) else 0) else 0) =
      ∑ j ∈ Finset.range (N + 1),
        (if (4 : ℝ) ^ (j + 1) ≤ t then (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (4 : ℝ) ^ (j + 1) ≤ t
    · simp only [hj, ↓reduceIte]
      exact hE3_4 j (lt_of_le_of_lt hj ht3)
    · simp [hj]
  have hS3 : ∑ j ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (if 2 * (3 : ℝ) ^ b ≤ t then
        (if 2 * (4 : ℝ) ^ j ≤ 2 * (3 : ℝ) ^ b ∧ 2 * (3 : ℝ) ^ b < (4 : ℝ) ^ (j + 1) then
          (1 : ℝ) else 0) else 0) =
      ∑ b ∈ Finset.range (N + 1),
        (if 2 * (3 : ℝ) ^ b ≤ t then (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : 2 * (3 : ℝ) ^ b ≤ t
    · simp only [hb, ↓reduceIte]
      exact hE4_2 b (lt_of_le_of_lt hb ht4)
    · simp [hb]
  have hS4 : ∑ j ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (if (3 : ℝ) ^ (b + 1) ≤ t then
        (if 2 * (4 : ℝ) ^ j ≤ (3 : ℝ) ^ (b + 1) ∧ (3 : ℝ) ^ (b + 1) < (4 : ℝ) ^ (j + 1) then
          (1 : ℝ) else 0) else 0) =
      ∑ b ∈ Finset.range (N + 1),
        (if (3 : ℝ) ^ (b + 1) ≤ t then (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : (3 : ℝ) ^ (b + 1) ≤ t
    · simp only [hb, ↓reduceIte]
      exact hE4_3 b (lt_of_le_of_lt hb ht4)
    · simp [hb]
  rw [hS1, hS2, hS3, hS4]
  ring

open Classical in
lemma B_ind_decomp {t : ℝ} {N : ℕ} (ht1 : 1 ≤ t) (ht4 : t < (4 : ℝ) ^ N)
    (ht3 : t < 10 * (3 : ℝ) ^ N) :
    (if t ∈ B then (1 : ℝ) else 0) =
      ∑ b ∈ Finset.range N,
        ((if 10 * (3 : ℝ) ^ b ≤ t then (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) -
          (if 12 * (3 : ℝ) ^ b ≤ t then (if 12 * (3 : ℝ) ^ b ∈ B4 then 1 else 0) else 0)) +
      ∑ j ∈ Finset.range N,
        ((if (4 : ℝ) ^ j ≤ t then (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) -
          (if 5 / 4 * (4 : ℝ) ^ j ≤ t then (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then 1 else 0) else 0))
              := by
  classical
  have hmul : (if t ∈ B then (1 : ℝ) else 0) =
      (if t ∈ B3 then (1 : ℝ) else 0) * (if t ∈ B4 then (1 : ℝ) else 0) := by
    by_cases h3 : t ∈ B3 <;> by_cases h4 : t ∈ B4 <;> simp [B, h3, h4]
  rw [hmul, B3_ind_eq ht1 ht3, B4_ind_eq ht1 ht4, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hne_10_4 : ∀ b j : ℕ, 10 * (3 : ℝ) ^ b ≠ (4 : ℝ) ^ j := by
    intro b j h
    have hnat : 10 * 3 ^ b = 4 ^ j := by exact_mod_cast h
    have h5 : 5 ∣ 4 ^ j := ⟨2 * 3 ^ b, by linarith⟩
    have hcop : Nat.Coprime 5 (4 ^ j) := (by decide : Nat.Coprime 5 4).pow_right j
    have hd := Nat.dvd_gcd (dvd_refl 5) h5
    rw [hcop] at hd
    omega
  have hne_10_54 : ∀ b j : ℕ, 10 * (3 : ℝ) ^ b ≠ 5 / 4 * (4 : ℝ) ^ j := by
    intro b j h
    have hnat : 40 * 3 ^ b = 5 * 4 ^ j := by
      have : 40 * (3 : ℝ) ^ b = 5 * (4 : ℝ) ^ j := by linarith
      exact_mod_cast this
    have h8 : 8 * 3 ^ b = 4 ^ j := by omega
    by_cases hj : j ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · have : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
        omega
      · have : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
        omega
    · have h3 : 3 ^ b = 2 ^ (2 * j - 3) := by
        have h2j : 4 ^ j = 2 ^ (2 * j) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        have h23 : 8 * 2 ^ (2 * j - 3) = 2 ^ (2 * j) := by
          calc 8 * 2 ^ (2 * j - 3) = 2 ^ 3 * 2 ^ (2 * j - 3) := by norm_num
            _ = 2 ^ (3 + (2 * j - 3)) := by rw [← pow_add]
            _ = 2 ^ (2 * j) := by congr 1; omega
        omega
      have hcop : Nat.Coprime (3 ^ b) (2 ^ (2 * j - 3)) :=
        ((by decide : Nat.Coprime 3 2).pow_left b).pow_right _
      rw [← h3, Nat.coprime_self] at hcop
      have h1 : 1 < 2 ^ (2 * j - 3) := one_lt_pow₀ (by norm_num) (by omega)
      omega
  have hne_12_4 : ∀ b j : ℕ, 12 * (3 : ℝ) ^ b ≠ (4 : ℝ) ^ j := by
    intro b j h
    have hnat : 12 * 3 ^ b = 4 ^ j := by exact_mod_cast h
    have h3 : 3 ∣ 4 ^ j := ⟨4 * 3 ^ b, by linarith⟩
    have hcop : Nat.Coprime 3 (4 ^ j) := (by decide : Nat.Coprime 3 4).pow_right j
    have hd := Nat.dvd_gcd (dvd_refl 3) h3
    rw [hcop] at hd
    omega
  have hne_12_54 : ∀ b j : ℕ, 12 * (3 : ℝ) ^ b ≠ 5 / 4 * (4 : ℝ) ^ j := by
    intro b j h
    have hnat : 48 * 3 ^ b = 5 * 4 ^ j := by
      have : 48 * (3 : ℝ) ^ b = 5 * (4 : ℝ) ^ j := by linarith
      exact_mod_cast this
    have h3 : 3 ∣ 5 * 4 ^ j := ⟨16 * 3 ^ b, by linarith⟩
    have hcop : Nat.Coprime 3 (5 * 4 ^ j) :=
      (by decide : Nat.Coprime 3 5).mul_right ((by decide : Nat.Coprime 3 4).pow_right j)
    have hd := Nat.dvd_gcd (dvd_refl 3) h3
    rw [hcop] at hd
    omega
  have hterm : ∀ b j : ℕ,
      ((if 10 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if 12 * (3 : ℝ) ^ b ≤ t then 1 else 0)) *
      ((if (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if 5 / 4 * (4 : ℝ) ^ j ≤ t then 1 else 0)) =
      (if 10 * (3 : ℝ) ^ b ≤ t then
        (if (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b ∧ 10 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          (1 : ℝ) else 0) else 0) -
      (if 12 * (3 : ℝ) ^ b ≤ t then
        (if (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b ∧ 12 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          1 else 0) else 0) +
      (if (4 : ℝ) ^ j ≤ t then
        (if 10 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          1 else 0) else 0) -
      (if 5 / 4 * (4 : ℝ) ^ j ≤ t then
        (if 10 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j ∧ 5 / 4 * (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          1 else 0) else 0) := by
    intro b j
    have huv : 10 * (3 : ℝ) ^ b < 12 * (3 : ℝ) ^ b := by
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      linarith
    have hwz : (4 : ℝ) ^ j < 5 / 4 * (4 : ℝ) ^ j := by
      have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      linarith
    have hprod : ((if 10 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) -
        (if 12 * (3 : ℝ) ^ b ≤ t then 1 else 0)) *
        ((if (4 : ℝ) ^ j ≤ t then (1 : ℝ) else 0) -
        (if 5 / 4 * (4 : ℝ) ^ j ≤ t then 1 else 0)) =
        if 10 * (3 : ℝ) ^ b ≤ t ∧ t < 12 * (3 : ℝ) ^ b ∧
          (4 : ℝ) ^ j ≤ t ∧ t < 5 / 4 * (4 : ℝ) ^ j then 1 else 0 := by
      simp_rw [ite_and]
      split_ifs <;> linarith
    have h_ii := indicator_inter_intervals (t := t) huv hwz (hne_12_54 b j) (hne_10_54 b j)
      (hne_12_4 b j)
    have h0 : (if 10 * (3 : ℝ) ^ b = (4 : ℝ) ^ j ∧ 10 * (3 : ℝ) ^ b ≤ t then (1 : ℝ) else 0) =
        0 := by
      simp [hne_10_4 b j]
    rw [hprod, h_ii, h0, sub_zero]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hB4_10 : ∀ b : ℕ, 10 * (3 : ℝ) ^ b < (4 : ℝ) ^ N →
      (∑ j ∈ Finset.range N,
        if (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b ∧ 10 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          (1 : ℝ) else 0) = if 10 * (3 : ℝ) ^ b ∈ B4 then 1 else 0 := by
    intro b hbN
    have h := B4_ind_eq (by have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num); linarith) hbN
    have hterm' : ∀ j : ℕ,
        (if (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b then (1 : ℝ) else 0) -
          (if 5 / 4 * (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b then 1 else 0) =
        if (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b ∧
            10 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then 1 else 0 := by
      intro j
      have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h; exact h.symm
  have hB4_12 : ∀ b : ℕ, 12 * (3 : ℝ) ^ b < (4 : ℝ) ^ N →
      (∑ j ∈ Finset.range N,
        if (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b ∧ 12 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          (1 : ℝ) else 0) = if 12 * (3 : ℝ) ^ b ∈ B4 then 1 else 0 := by
    intro b hbN
    have h := B4_ind_eq (by have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num); linarith) hbN
    have hterm' : ∀ j : ℕ,
        (if (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b then (1 : ℝ) else 0) -
          (if 5 / 4 * (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b then 1 else 0) =
        if (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b ∧
            12 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then 1 else 0 := by
      intro j
      have : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h; exact h.symm
  have hB3_4 : ∀ j : ℕ, (4 : ℝ) ^ j < 10 * (3 : ℝ) ^ N →
      (∑ b ∈ Finset.range N,
        if 10 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          (1 : ℝ) else 0) = if (4 : ℝ) ^ j ∈ B3 then 1 else 0 := by
    intro j hjN
    have h := B3_ind_eq (one_le_pow₀ (by norm_num)) hjN
    have hterm' : ∀ b : ℕ,
        (if 10 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j then (1 : ℝ) else 0) -
          (if 12 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j then 1 else 0) =
        if 10 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then 1 else 0 := by
      intro b
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h; exact h.symm
  have hB3_54 : ∀ j : ℕ, 5 / 4 * (4 : ℝ) ^ j < 10 * (3 : ℝ) ^ N →
      (∑ b ∈ Finset.range N,
        if 10 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j ∧ 5 / 4 * (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          (1 : ℝ) else 0) = if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then 1 else 0 := by
    intro j hjN
    have h := B3_ind_eq (by have : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith) hjN
    have hterm' : ∀ b : ℕ,
        (if 10 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j then (1 : ℝ) else 0) -
          (if 12 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j then 1 else 0) =
        if 10 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j ∧ 5 / 4 * (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          1 else 0 := by
      intro b
      have : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      rw [ite_and]
      split_ifs <;> linarith
    simp_rw [hterm'] at h; exact h.symm
  have hS1 : ∑ b ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (if 10 * (3 : ℝ) ^ b ≤ t then
        (if (4 : ℝ) ^ j ≤ 10 * (3 : ℝ) ^ b ∧ 10 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          (1 : ℝ) else 0) else 0) =
      ∑ b ∈ Finset.range N,
        (if 10 * (3 : ℝ) ^ b ≤ t then (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) := by
    apply Finset.sum_congr rfl; intro b _
    by_cases hb : 10 * (3 : ℝ) ^ b ≤ t
    · simp only [hb, ↓reduceIte]; exact hB4_10 b (lt_of_le_of_lt hb ht4)
    · simp [hb]
  have hS2 : ∑ b ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (if 12 * (3 : ℝ) ^ b ≤ t then
        (if (4 : ℝ) ^ j ≤ 12 * (3 : ℝ) ^ b ∧ 12 * (3 : ℝ) ^ b < 5 / 4 * (4 : ℝ) ^ j then
          (1 : ℝ) else 0) else 0) =
      ∑ b ∈ Finset.range N,
        (if 12 * (3 : ℝ) ^ b ≤ t then (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) := by
    apply Finset.sum_congr rfl; intro b _
    by_cases hb : 12 * (3 : ℝ) ^ b ≤ t
    · simp only [hb, ↓reduceIte]; exact hB4_12 b (lt_of_le_of_lt hb ht4)
    · simp [hb]
  have hS3 : ∑ b ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (if (4 : ℝ) ^ j ≤ t then
        (if 10 * (3 : ℝ) ^ b ≤ (4 : ℝ) ^ j ∧ (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          (1 : ℝ) else 0) else 0) =
      ∑ j ∈ Finset.range N,
        (if (4 : ℝ) ^ j ≤ t then (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    by_cases hj : (4 : ℝ) ^ j ≤ t
    · simp only [hj, ↓reduceIte]; exact hB3_4 j (lt_of_le_of_lt hj ht3)
    · simp [hj]
  have hS4 : ∑ b ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (if 5 / 4 * (4 : ℝ) ^ j ≤ t then
        (if 10 * (3 : ℝ) ^ b ≤ 5 / 4 * (4 : ℝ) ^ j ∧ 5 / 4 * (4 : ℝ) ^ j < 12 * (3 : ℝ) ^ b then
          (1 : ℝ) else 0) else 0) =
      ∑ j ∈ Finset.range N,
        (if 5 / 4 * (4 : ℝ) ^ j ≤ t then
          (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    by_cases hj : 5 / 4 * (4 : ℝ) ^ j ≤ t
    · simp only [hj, ↓reduceIte]; exact hB3_54 j (lt_of_le_of_lt hj ht3)
    · simp [hj]
  rw [hS1, hS2, hS3, hS4]
  ring

lemma tendsto_tsum_N6_series {a : ℕ → ℝ} {r : ℝ} (hr1 : 1 < r) (ha_bdd : ∀ k, |a k| ≤ 1)
    {x0 : ℝ} (hx0 : 0 < x0) :
    Filter.Tendsto
      (fun n : ℕ => ∑' k : ℕ, a k * (N6 ((n : ℝ) / (x0 * r ^ k)) : ℝ) / n)
      Filter.atTop (nhds (∑' k : ℕ, a k / (3 * (x0 * r ^ k)))) := by
  have hsum : Summable (fun k : ℕ => (x0⁻¹) * (r⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr1)).mul_left _
  have hlim : ∀ k : ℕ, Filter.Tendsto
      (fun n : ℕ => a k * (N6 ((n : ℝ) / (x0 * r ^ k)) : ℝ) / n)
      Filter.atTop (nhds (a k / (3 * (x0 * r ^ k)))) := by
    intro k
    have hx : 0 < x0 * r ^ k := by positivity
    have h := (tendsto_N6_div hx).const_mul (a k)
    convert h using 2 <;> ring
  have hbound : ∀ᶠ (n : ℕ) in Filter.atTop, ∀ k : ℕ,
      ‖a k * (N6 ((n : ℝ) / (x0 * r ^ k)) : ℝ) / n‖ ≤ x0⁻¹ * (r⁻¹) ^ k := by
    refine Filter.eventually_atTop.mpr ⟨1, fun (n : ℕ) hn k => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hxk : 0 < x0 * r ^ k := by positivity
    have hN6_nn : (0 : ℝ) ≤ N6 ((n : ℝ) / (x0 * r ^ k)) := Nat.cast_nonneg _
    have hN6_le := N6_le_self (div_nonneg hn0.le hxk.le)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hn0, abs_of_nonneg hN6_nn]
    calc |a k| * (N6 ((n : ℝ) / (x0 * r ^ k)) : ℝ) / n
        ≤ 1 * ((n : ℝ) / (x0 * r ^ k)) / n := by
          gcongr; exact ha_bdd k
      _ = x0⁻¹ * (r⁻¹) ^ k := by rw [inv_pow]; field_simp
  exact tendsto_tsum_of_dominated_convergence hsum hlim hbound

/-- **Theorem 1.2**: `U(n) / n → c` where `180 * c = 32 + Σ_4 + Σ_3`. -/
theorem theorem_1_2 :
    Filter.Tendsto (fun n : ℕ => (U n : ℝ) / n) Filter.atTop (nhds c) := by
  classical
  have h_U_decomp : ∀ n : ℕ, 1 ≤ n →
      (U n : ℝ) / n =
        (N6 n : ℝ) / n +
        (∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
          (⌊Real.logb 4 ((n : ℝ) / m)⌋₊ : ℝ)) / n +
        (∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6),
          (⌊Real.logb 3 ((n : ℝ) / m)⌋₊ : ℝ)) / n +
        (∑' j : ℕ, (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (4 : ℝ) ^ j)) : ℝ) / n) -
        (∑' j : ℕ, (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (4 * (4 : ℝ) ^ j)) : ℝ) / n) +
        (∑' b : ℕ, (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (∑' b : ℕ, (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (3 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (N6 ((n : ℝ) / 2) : ℝ) / n -
        (∑' b : ℕ, (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (10 * (3 : ℝ) ^ b)) : ℝ) / n) +
        (∑' b : ℕ, (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (12 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (∑' j : ℕ, (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (1 * (4 : ℝ) ^ j)) : ℝ) / n) +
        (∑' j : ℕ, (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (5 / 4 * (4 : ℝ) ^ j)) : ℝ) / n) := by
    intro n hn
    let M := (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)
    have hU_R : (U n : ℝ) = ∑ m ∈ M, ((R ((n : ℝ) / m) : ℝ) -
        (if (n : ℝ) / m ∈ B then (1 : ℝ) else 0)) := by
      unfold U
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
        rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
      have hR1 : 1 ≤ R ((n : ℝ) / m) := by
        unfold R; rw [if_neg (not_lt_of_ge hnm1)]; omega
      split_ifs <;> simp [Nat.cast_sub (by omega : _ ≤ R ((n : ℝ) / m))]
    have hR_m : ∀ m ∈ M, (R ((n : ℝ) / m) : ℝ) = 1 +
        (⌊Real.logb 4 ((n : ℝ) / m)⌋₊ : ℝ) + (⌊Real.logb 3 ((n : ℝ) / m)⌋₊ : ℝ) +
        (if (n : ℝ) / m ∈ E then 1 else 0) := by
      intro m hm
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
        rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
      unfold R
      rw [if_neg (not_lt_of_ge hnm1)]
      push_cast
      norm_cast
    have hE_sum : (∑ m ∈ M, (if (n : ℝ) / m ∈ E then (1 : ℝ) else 0)) / n =
        (∑' j : ℕ, (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (4 : ℝ) ^ j)) : ℝ) / n) -
        (∑' j : ℕ, (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (4 * (4 : ℝ) ^ j)) : ℝ) / n) +
        (∑' b : ℕ, (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (∑' b : ℕ, (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (3 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (N6 ((n : ℝ) / 2) : ℝ) / n := by
      have hn4 : (n : ℝ) < (4 : ℝ) ^ (n + 1) := by
        have : n < 4 ^ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n)
          (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) (n + 1)))
        exact_mod_cast this
      have hn3 : (n : ℝ) < (3 : ℝ) ^ (n + 1) := by
        have : n < 3 ^ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n)
          (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) (n + 1)))
        exact_mod_cast this
      have hEm : ∀ m ∈ M, (if (n : ℝ) / m ∈ E then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.range (n + 1),
            ((if 2 * (4 : ℝ) ^ j ≤ (n : ℝ) / m then
              (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) else 0) -
             (if (4 : ℝ) ^ (j + 1) ≤ (n : ℝ) / m then
              (if (4 : ℝ) ^ (j + 1) ∈ E3 then 1 else 0) else 0)) +
          ∑ b ∈ Finset.range (n + 1),
            ((if 2 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
              (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) else 0) -
             (if (3 : ℝ) ^ (b + 1) ≤ (n : ℝ) / m then
              (if (3 : ℝ) ^ (b + 1) ∈ E4 then 1 else 0) else 0)) -
          (if 2 ≤ (n : ℝ) / m then 1 else 0) := by
        intro m hm
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        have hmn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
          rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
        have hle_n : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hm1)
        exact E_ind_decomp hnm1 (lt_of_le_of_lt hle_n hn4) (lt_of_le_of_lt hle_n hn3)
      rw [Finset.sum_congr rfl hEm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [Finset.sum_comm (s := M)]
      have hswap1 : ∀ j : ℕ, (∑ m ∈ M, if 2 * (4 : ℝ) ^ j ≤ (n : ℝ) / m then
          (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) else 0) =
          (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (2 * (4 : ℝ) ^ j)) : ℝ) := by
        intro j
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        exact sum_filter_const_le_div (by linarith) _
      have hswap2 : ∀ j : ℕ, (∑ m ∈ M, if (4 : ℝ) ^ (j + 1) ≤ (n : ℝ) / m then
          (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) else 0) =
          (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (4 * (4 : ℝ) ^ j)) : ℝ) := by
        intro j
        have heq : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by rw [pow_succ]; ring
        rw [heq]
        exact sum_filter_const_le_div
          (by have : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith) _
      have hswap3 : ∀ b : ℕ, (∑ m ∈ M, if 2 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
          (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) else 0) =
          (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (2 * (3 : ℝ) ^ b)) : ℝ) := by
        intro b
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        exact sum_filter_const_le_div (by linarith) _
      have hswap4 : ∀ b : ℕ, (∑ m ∈ M, if (3 : ℝ) ^ (b + 1) ≤ (n : ℝ) / m then
          (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) else 0) =
          (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (3 * (3 : ℝ) ^ b)) : ℝ) := by
        intro b
        have heq : (3 : ℝ) ^ (b + 1) = 3 * (3 : ℝ) ^ b := by rw [pow_succ]; ring
        rw [heq]
        exact sum_filter_const_le_div
          (by have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num); linarith) _
      have hswap5 : ∑ m ∈ M, (if 2 ≤ (n : ℝ) / m then (1 : ℝ) else 0) = (N6 ((n : ℝ) / 2) : ℝ) := by
        simpa using sum_filter_const_le_div (by norm_num : (1 : ℝ) ≤ 2) 1
      simp_rw [hswap1, hswap2, hswap3, hswap4, hswap5]
      have htsum1 : ∑ j ∈ Finset.range (n + 1), (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (4 : ℝ) ^ j)) : ℝ) / n =
          ∑' j : ℕ, (if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (2 * (4 : ℝ) ^ j)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun j hj => ?_
        have hlt : (n : ℝ) / (2 * (4 : ℝ) ^ j) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ j := by rw [Finset.mem_range, not_lt] at hj; exact hj
          have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ j := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum2 : ∑ j ∈ Finset.range (n + 1), (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (4 * (4 : ℝ) ^ j)) : ℝ) / n =
          ∑' j : ℕ, (if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (4 * (4 : ℝ) ^ j)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun j hj => ?_
        have hlt : (n : ℝ) / (4 * (4 : ℝ) ^ j) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ j := by rw [Finset.mem_range, not_lt] at hj; exact hj
          have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ j := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum3 : ∑ b ∈ Finset.range (n + 1), (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (2 * (3 : ℝ) ^ b)) : ℝ) / n =
          ∑' b : ℕ, (if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (2 * (3 : ℝ) ^ b)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun b hb => ?_
        have hlt : (n : ℝ) / (2 * (3 : ℝ) ^ b) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ b := by rw [Finset.mem_range, not_lt] at hb; exact hb
          have : (3 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ b := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum4 : ∑ b ∈ Finset.range (n + 1), (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (3 * (3 : ℝ) ^ b)) : ℝ) / n =
          ∑' b : ℕ, (if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (3 * (3 : ℝ) ^ b)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun b hb => ?_
        have hlt : (n : ℝ) / (3 * (3 : ℝ) ^ b) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ b := by rw [Finset.mem_range, not_lt] at hb; exact hb
          have : (3 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ b := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      simp only [sub_div, add_div, Finset.sum_div]
      rw [htsum1, htsum2, htsum3, htsum4]
      ring
    have hB_sum : (∑ m ∈ M, (if (n : ℝ) / m ∈ B then (1 : ℝ) else 0)) / n =
        (∑' b : ℕ, (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (10 * (3 : ℝ) ^ b)) : ℝ) / n) -
        (∑' b : ℕ, (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (12 * (3 : ℝ) ^ b)) : ℝ) / n) +
        (∑' j : ℕ, (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (1 * (4 : ℝ) ^ j)) : ℝ) / n) -
        (∑' j : ℕ, (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (5 / 4 * (4 : ℝ) ^ j)) : ℝ) / n) := by
      have hn4 : (n : ℝ) < (4 : ℝ) ^ (n + 1) := by
        have : n < 4 ^ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n)
          (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) (n + 1)))
        exact_mod_cast this
      have hn3 : (n : ℝ) < 10 * (3 : ℝ) ^ (n + 1) := by
        have : n < 3 ^ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n)
          (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) (n + 1)))
        have : (n : ℝ) < (3 : ℝ) ^ (n + 1) := by exact_mod_cast this
        linarith
      have hBm : ∀ m ∈ M, (if (n : ℝ) / m ∈ B then (1 : ℝ) else 0) =
          ∑ b ∈ Finset.range (n + 1),
            ((if 10 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
              (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) -
             (if 12 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
              (if 12 * (3 : ℝ) ^ b ∈ B4 then 1 else 0) else 0)) +
          ∑ j ∈ Finset.range (n + 1),
            ((if (4 : ℝ) ^ j ≤ (n : ℝ) / m then
              (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) -
             (if 5 / 4 * (4 : ℝ) ^ j ≤ (n : ℝ) / m then
              (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then 1 else 0) else 0)) := by
        intro m hm
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        have hmn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hnm1 : (1 : ℝ) ≤ (n : ℝ) / m := by
          rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]; exact_mod_cast hmn
        have hle_n : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hm1)
        exact B_ind_decomp hnm1 (lt_of_le_of_lt hle_n hn4) (lt_of_le_of_lt hle_n hn3)
      rw [Finset.sum_congr rfl hBm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [Finset.sum_comm (s := M)]
      have hswap1 : ∀ b : ℕ, (∑ m ∈ M, if 10 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
          (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) =
          (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (10 * (3 : ℝ) ^ b)) : ℝ) := by
        intro b
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        exact sum_filter_const_le_div (by linarith) _
      have hswap2 : ∀ b : ℕ, (∑ m ∈ M, if 12 * (3 : ℝ) ^ b ≤ (n : ℝ) / m then
          (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) else 0) =
          (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (12 * (3 : ℝ) ^ b)) : ℝ) := by
        intro b
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        exact sum_filter_const_le_div (by linarith) _
      have hswap3 : ∀ j : ℕ, (∑ m ∈ M, if (4 : ℝ) ^ j ≤ (n : ℝ) / m then
          (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) =
          (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (1 * (4 : ℝ) ^ j)) : ℝ) := by
        intro j; rw [one_mul]; exact sum_filter_const_le_div (one_le_pow₀ (by norm_num)) _
      have hswap4 : ∀ j : ℕ, (∑ m ∈ M, if 5 / 4 * (4 : ℝ) ^ j ≤ (n : ℝ) / m then
          (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) else 0) =
          (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (5 / 4 * (4 : ℝ) ^ j)) : ℝ) := by
        intro j
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        exact sum_filter_const_le_div (by linarith) _
      simp_rw [hswap1, hswap2, hswap3, hswap4]
      have htsum1 : ∑ b ∈ Finset.range (n + 1), (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (10 * (3 : ℝ) ^ b)) : ℝ) / n =
          ∑' b : ℕ, (if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (10 * (3 : ℝ) ^ b)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun b hb => ?_
        have hlt : (n : ℝ) / (10 * (3 : ℝ) ^ b) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ b := by rw [Finset.mem_range, not_lt] at hb; exact hb
          have : (3 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ b := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum2 : ∑ b ∈ Finset.range (n + 1), (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (12 * (3 : ℝ) ^ b)) : ℝ) / n =
          ∑' b : ℕ, (if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (12 * (3 : ℝ) ^ b)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun b hb => ?_
        have hlt : (n : ℝ) / (12 * (3 : ℝ) ^ b) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ b := by rw [Finset.mem_range, not_lt] at hb; exact hb
          have : (3 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ b := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum3 : ∑ j ∈ Finset.range (n + 1), (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (1 * (4 : ℝ) ^ j)) : ℝ) / n =
          ∑' j : ℕ, (if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (1 * (4 : ℝ) ^ j)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun j hj => ?_
        have hlt : (n : ℝ) / (1 * (4 : ℝ) ^ j) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ j := by rw [Finset.mem_range, not_lt] at hj; exact hj
          have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ j := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      have htsum4 : ∑ j ∈ Finset.range (n + 1), (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
          (N6 ((n : ℝ) / (5 / 4 * (4 : ℝ) ^ j)) : ℝ) / n =
          ∑' j : ℕ, (if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0) *
            (N6 ((n : ℝ) / (5 / 4 * (4 : ℝ) ^ j)) : ℝ) / n := by
        symm; refine tsum_eq_sum fun j hj => ?_
        have hlt : (n : ℝ) / (5 / 4 * (4 : ℝ) ^ j) < 1 := by
          rw [div_lt_one (by positivity)]
          have hge : n + 1 ≤ j := by rw [Finset.mem_range, not_lt] at hj; exact hj
          have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ j := by
            norm_cast; exact Nat.pow_le_pow_right (by norm_num) hge
          linarith
        rw [N6_zero_of_lt_one hlt]; simp
      simp only [sub_div, add_div, Finset.sum_div]
      rw [htsum1, htsum2, htsum3, htsum4]
      ring
    have hM_card : (∑ m ∈ M, (1 : ℝ)) / n = (N6 n : ℝ) / n := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : M.card = N6 n := by
        unfold N6 M
        have : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
        rw [this]
      rw [this]
    rw [hU_R, Finset.sum_sub_distrib, Finset.sum_congr rfl hR_m]
    simp_rw [Finset.sum_add_distrib]
    rw [sub_div, add_div, add_div, add_div, hM_card, hE_sum, hB_sum]
    ring
  -- Now take limits of each of the 12 terms
  have ht1 := tendsto_N6_div (by norm_num : (0 : ℝ) < 1)
  simp only [div_one, mul_one] at ht1
  have ht2 := tendsto_sum_floor_logb_div (by norm_num : 1 < 4)
  have ht3 := tendsto_sum_floor_logb_div (by norm_num : 1 < 3)
  have ht4 := tendsto_tsum_N6_series
    (a := fun j : ℕ => if 2 * (4 : ℝ) ^ j ∈ E3 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 4)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 2)
  have ht5 := tendsto_tsum_N6_series
    (a := fun j : ℕ => if (4 : ℝ) ^ (j + 1) ∈ E3 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 4)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 4)
  have ht6 := tendsto_tsum_N6_series
    (a := fun b : ℕ => if 2 * (3 : ℝ) ^ b ∈ E4 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 3)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 2)
  have ht7 := tendsto_tsum_N6_series
    (a := fun b : ℕ => if (3 : ℝ) ^ (b + 1) ∈ E4 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 3)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 3)
  have ht8 := tendsto_N6_div (by norm_num : (0 : ℝ) < 2)
  have ht9 := tendsto_tsum_N6_series
    (a := fun b : ℕ => if 10 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 3)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 10)
  have ht10 := tendsto_tsum_N6_series
    (a := fun b : ℕ => if 12 * (3 : ℝ) ^ b ∈ B4 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 3)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 12)
  have ht11 := tendsto_tsum_N6_series
    (a := fun j : ℕ => if (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 4)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 1)
  have ht12 := tendsto_tsum_N6_series
    (a := fun j : ℕ => if 5 / 4 * (4 : ℝ) ^ j ∈ B3 then (1 : ℝ) else 0)
    (by norm_num : (1 : ℝ) < 4)
    (fun k => by split_ifs <;> norm_num) (by norm_num : (0 : ℝ) < 5 / 4)
  have hcomb := (((((((((((ht1.add ht2).add ht3).add ht4).sub ht5).add ht6).sub ht7).sub ht8).sub
    ht9).add ht10).sub ht11).add ht12)
  have heq_lim : 1 / 3 + 1 / (3 * ((4 : ℝ) - 1)) + 1 / (3 * ((3 : ℝ) - 1)) +
      (∑' k : ℕ, (if 2 * (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (2 * (4 : ℝ) ^ k))) -
      (∑' k : ℕ, (if (4 : ℝ) ^ (k + 1) ∈ E3 then (1 : ℝ) else 0) / (3 * (4 * (4 : ℝ) ^ k))) +
      (∑' k : ℕ, (if 2 * (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (2 * (3 : ℝ) ^ k))) -
      (∑' k : ℕ, (if (3 : ℝ) ^ (k + 1) ∈ E4 then (1 : ℝ) else 0) / (3 * (3 * (3 : ℝ) ^ k))) -
      1 / (3 * 2) -
      (∑' k : ℕ, (if 10 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (10 * (3 : ℝ) ^ k))) +
      (∑' k : ℕ, (if 12 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (12 * (3 : ℝ) ^ k))) -
      (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (1 * (4 : ℝ) ^ k))) +
      (∑' k : ℕ, (if 5 / 4 * (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) /
        (3 * (5 / 4 * (4 : ℝ) ^ k))) = c := by
    have h4_shift : (∑' k : ℕ, (if (4 : ℝ) ^ (k + 1) ∈ E3 then (1 : ℝ) else 0) /
        (3 * (4 * (4 : ℝ) ^ k))) =
        ∑' k : ℕ, (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k) := by
      have hs : Summable (fun k : ℕ =>
          (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k)) := by
        refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
            1)).of_nonneg_of_le
          (fun k => by split_ifs <;> positivity) (fun k => ?_)
        split_ifs
        · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
        · rw [zero_div]; positivity
      simp_rw [← pow_succ']
      rw [Summable.tsum_eq_zero_add hs]
      have h1_not_E3 : (4 : ℝ) ^ 0 ∉ E3 := by
        rintro ⟨_, ⟨b, rfl⟩, hb1, _⟩
        have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        norm_num at hb1; linarith
      simp only [h1_not_E3, ↓reduceIte, zero_div, zero_add]
    have h3_shift : (∑' k : ℕ, (if (3 : ℝ) ^ (k + 1) ∈ E4 then (1 : ℝ) else 0) /
        (3 * (3 * (3 : ℝ) ^ k))) =
        ∑' k : ℕ, (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k) := by
      have hs : Summable (fun k : ℕ =>
          (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k)) := by
        refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) <
            1)).of_nonneg_of_le
          (fun k => by split_ifs <;> positivity) (fun k => ?_)
        split_ifs
        · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]
        · rw [zero_div]; positivity
      have h_eq : (∑' k : ℕ, (if (3 : ℝ) ^ (k + 1) ∈ E4 then (1 : ℝ) else 0) /
          (3 * (3 * (3 : ℝ) ^ k))) =
          ∑' k : ℕ, (if (3 : ℝ) ^ (k + 1) ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ (k + 1)) := by
        congr 1; ext k; rw [pow_succ']
      rw [h_eq, Summable.tsum_eq_zero_add hs]
      have h1_not_E4 : (3 : ℝ) ^ 0 ∉ E4 := by
        rintro ⟨_, ⟨j, rfl⟩, hj1, _⟩
        have : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        norm_num at hj1; linarith
      simp only [h1_not_E4, ↓reduceIte, zero_div, zero_add]
    have h54_shift : (∑' k : ℕ, (if 5 / 4 * (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) /
        (3 * (5 / 4 * (4 : ℝ) ^ k))) =
        (∑' k : ℕ, (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨ 8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k)
          then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k))) - 4 / 15 := by
      have hs1 : Summable (fun k : ℕ =>
          (if 5 / 4 * (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k))) := by
        refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
            1)).of_nonneg_of_le
          (fun k => by split_ifs <;> positivity) (fun k => ?_)
        split_ifs
        · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
        · rw [zero_div]; positivity
      have hs2 : Summable (fun k : ℕ =>
          (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨ 8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k)
            then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k))) := by
        refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
            1)).of_nonneg_of_le
          (fun k => by split_ifs <;> positivity) (fun k => ?_)
        split_ifs
        · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
        · rw [zero_div]; positivity
      rw [Summable.tsum_eq_zero_add hs1, Summable.tsum_eq_zero_add hs2]
      have h0_not_B3 : 5 / 4 * (4 : ℝ) ^ 0 ∉ B3 := by
        rintro ⟨_, ⟨b, rfl⟩, hb1, _⟩
        have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        norm_num at hb1; linarith
      have hm0 : mantissa 3 ((4 : ℝ) ^ 0) = 1 := by
        unfold mantissa; norm_num [Real.logb_one]
      have htail : (∑' k : ℕ, (if 5 / 4 * (4 : ℝ) ^ (k + 1) ∈ B3 then (1 : ℝ) else 0) /
          (3 * (5 / 4 * (4 : ℝ) ^ (k + 1)))) =
          ∑' k : ℕ, (if mantissa 3 ((4 : ℝ) ^ (k + 1)) < 16 / 15 ∨
            8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ (k + 1)) then (1 : ℝ) else 0) /
            (3 * (5 / 4 * (4 : ℝ) ^ (k + 1))) := by
        apply tsum_congr; intro k
        simp only [mem_B3_five_fourths_pow4 (by omega : 1 ≤ k + 1)]
      rw [htail]
      simp only [h0_not_B3, ↓reduceIte, zero_div, zero_add, hm0]
      simp only [pow_zero, mul_one]
      have h16 : (1 : ℝ) < 16 / 15 ∨ 8 / 3 ≤ (1 : ℝ) := Or.inl (by norm_num)
      simp only [h16, ↓reduceIte]
      ring
    rw [h4_shift, h3_shift, h54_shift]
    -- Multiply both sides by 180 and match `φ` and `ψ`
    apply mul_left_cancel₀ (by norm_num : (180 : ℝ) ≠ 0)
    rw [c_formula]
    have h4_sum1 : Summable (fun k : ℕ =>
        (if 2 * (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (2 * (4 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h4_sum2 : Summable (fun k : ℕ =>
        (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k)) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h4_sum3 : Summable (fun k : ℕ =>
        (if (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (1 * (4 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h4_sum4 : Summable (fun k : ℕ =>
        (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨ 8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k)
          then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h3_sum1 : Summable (fun k : ℕ =>
        (if 2 * (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (2 * (3 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h3_sum2 : Summable (fun k : ℕ =>
        (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k)) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h3_sum3 : Summable (fun k : ℕ =>
        (if 10 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (10 * (3 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have h3_sum4 : Summable (fun k : ℕ =>
        (if 12 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (12 * (3 : ℝ) ^ k))) := by
      refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) <
          1)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]
      · rw [zero_div]; positivity
    have hS4 : 180 * ((∑' k : ℕ, (if 2 * (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) /
          (3 * (2 * (4 : ℝ) ^ k))) -
        (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k)) -
        (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (1 * (4 : ℝ) ^ k))) +
        (∑' k : ℕ, (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨ 8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k)
          then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k)))) =
        ∑' k : ℕ, φ (mantissa 3 ((4 : ℝ) ^ k)) * (4 : ℝ) ^ (-(k : ℤ)) := by
      rw [mul_add, mul_sub, mul_sub, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← tsum_mul_left]
      rw [← (h4_sum1.mul_left 180).tsum_sub (h4_sum2.mul_left 180)]
      rw [← ((h4_sum1.mul_left 180).sub (h4_sum2.mul_left 180)).tsum_sub (h4_sum3.mul_left 180)]
      rw [← (((h4_sum1.mul_left 180).sub (h4_sum2.mul_left 180)).sub
        (h4_sum3.mul_left 180)).tsum_add (h4_sum4.mul_left 180)]
      apply tsum_congr; intro k
      rw [mem_E3_two_pow4 k, mem_E3_pow4 k, mem_B3_pow4 k]
      unfold φ
      rw [zpow_neg, zpow_natCast]
      field_simp; ring
    have hS3 : 180 * ((∑' k : ℕ, (if 2 * (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) /
          (3 * (2 * (3 : ℝ) ^ k))) -
        (∑' k : ℕ, (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k)) -
        (∑' k : ℕ, (if 10 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (10 * (3 : ℝ) ^ k))) +
        (∑' k : ℕ, (if 12 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) /
          (3 * (12 * (3 : ℝ) ^ k)))) =
        ∑' k : ℕ, ψ (mantissa 4 ((3 : ℝ) ^ k)) * (3 : ℝ) ^ (-(k : ℤ)) := by
      rw [mul_add, mul_sub, mul_sub, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← tsum_mul_left]
      rw [← (h3_sum1.mul_left 180).tsum_sub (h3_sum2.mul_left 180)]
      rw [← ((h3_sum1.mul_left 180).sub (h3_sum2.mul_left 180)).tsum_sub (h3_sum3.mul_left 180)]
      rw [← (((h3_sum1.mul_left 180).sub (h3_sum2.mul_left 180)).sub
        (h3_sum3.mul_left 180)).tsum_add (h3_sum4.mul_left 180)]
      apply tsum_congr; intro k
      rw [mem_E4_two_pow3 k, mem_E4_pow3 k, mem_B4_ten_pow3 k, mem_B4_twelve_pow3 k]
      unfold ψ
      rw [zpow_neg, zpow_natCast]
      field_simp; ring
    calc 180 * (1 / 3 + 1 / (3 * ((4 : ℝ) - 1)) + 1 / (3 * ((3 : ℝ) - 1)) +
          (∑' k : ℕ, (if 2 * (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (2 * (4 : ℝ) ^ k))) -
          (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k)) +
          (∑' k : ℕ, (if 2 * (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (2 * (3 : ℝ) ^ k))) -
          (∑' k : ℕ, (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k)) -
          1 / (3 * 2) -
          (∑' k : ℕ, (if 10 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (10 * (3 : ℝ) ^ k))) +
          (∑' k : ℕ, (if 12 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) / (3 * (12 * (3 : ℝ) ^ k))) -
          (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (1 * (4 : ℝ) ^ k))) +
          ((∑' k : ℕ, (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨ 8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k)
            then (1 : ℝ) else 0) / (3 * (5 / 4 * (4 : ℝ) ^ k))) - 4 / 15))
        = 32 + 180 * ((∑' k : ℕ, (if 2 * (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) /
              (3 * (2 * (4 : ℝ) ^ k))) -
            (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ E3 then (1 : ℝ) else 0) / (3 * (4 : ℝ) ^ k)) -
            (∑' k : ℕ, (if (4 : ℝ) ^ k ∈ B3 then (1 : ℝ) else 0) / (3 * (1 * (4 : ℝ) ^ k))) +
            (∑' k : ℕ, (if mantissa 3 ((4 : ℝ) ^ k) < 16 / 15 ∨
              8 / 3 ≤ mantissa 3 ((4 : ℝ) ^ k) then (1 : ℝ) else 0) /
              (3 * (5 / 4 * (4 : ℝ) ^ k)))) +
          180 * ((∑' k : ℕ, (if 2 * (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) /
              (3 * (2 * (3 : ℝ) ^ k))) -
            (∑' k : ℕ, (if (3 : ℝ) ^ k ∈ E4 then (1 : ℝ) else 0) / (3 * (3 : ℝ) ^ k)) -
            (∑' k : ℕ, (if 10 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) /
              (3 * (10 * (3 : ℝ) ^ k))) +
            (∑' k : ℕ, (if 12 * (3 : ℝ) ^ k ∈ B4 then (1 : ℝ) else 0) /
              (3 * (12 * (3 : ℝ) ^ k)))) := by ring
      _ = 32 + ∑' k : ℕ, φ (mantissa 3 ((4 : ℝ) ^ k)) * (4 : ℝ) ^ (-(k : ℤ)) +
          ∑' k : ℕ, ψ (mantissa 4 ((3 : ℝ) ^ k)) * (3 : ℝ) ^ (-(k : ℤ)) := by
          rw [hS4, hS3]
  simp only [Nat.cast_ofNat] at hcomb
  rw [heq_lim] at hcomb
  exact hcomb.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => (h_U_decomp n hn).symm⟩)


private lemma nat_div_bounds {n m : ℕ} (hm : 1 ≤ m) :
    ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) ∧ (n : ℝ) / (m : ℝ) < ((n / m : ℕ) : ℝ) + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  constructor
  · rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self n m
  · rw [div_lt_iff₀ hm_pos]
    have hlt : n < (n / m + 1) * m := by
      have hdiv := Nat.div_add_mod n m
      have hmod := Nat.mod_lt n hm
      nlinarith
    exact_mod_cast hlt

private lemma floor_logb_div_eq_nat_log {k n m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ⌊Real.logb (k : ℝ) ((n : ℝ) / (m : ℝ))⌋₊ = Nat.log k (n / m) := by
  set q := n / m
  set r := Nat.log k q
  obtain ⟨hx_ge, hx_lt⟩ := nat_div_bounds (n := n) hm
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpow_le : (k : ℝ) ^ r ≤ (n : ℝ) / (m : ℝ) := by
    refine le_trans ?_ hx_ge
    exact_mod_cast Nat.pow_log_le_self k (by omega)
  have hpow_lt : (n : ℝ) / (m : ℝ) < (k : ℝ) ^ (r + 1) := by
    refine lt_of_lt_of_le hx_lt ?_
    have hlt : q + 1 ≤ k ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) q
    exact_mod_cast hlt
  have hx_pos : (0 : ℝ) < (n : ℝ) / (m : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  have hlog_ge : (r : ℝ) ≤ Real.logb (k : ℝ) ((n : ℝ) / (m : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le hk1 hx_pos]
    simpa [Real.rpow_natCast] using hpow_le
  have hlog_lt : Real.logb (k : ℝ) ((n : ℝ) / (m : ℝ)) < (r : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow hk1 hx_pos]
    have hrp : (k : ℝ) ^ ((r : ℝ) + 1) = (k : ℝ) ^ (r + 1) := by
      rw [← Real.rpow_natCast (k : ℝ) (r + 1)]
      push_cast
      rfl
    rw [hrp]
    exact hpow_lt
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg r) hlog_ge)).mpr ⟨hlog_ge, hlog_lt⟩

private lemma mem_E_div_iff {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    let q := n / m
    (n : ℝ) / (m : ℝ) ∈ E ↔ 2 * 4 ^ Nat.log 4 q ≤ q ∧ 2 * 3 ^ Nat.log 3 q ≤ q := by
  intro q
  obtain ⟨hx_ge, hx_lt⟩ := nat_div_bounds (n := n) hm
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have h4_le : 4 ^ Nat.log 4 q ≤ q := Nat.pow_log_le_self 4 (by omega)
  have h4_lt : q + 1 ≤ 4 ^ (Nat.log 4 q + 1) := Nat.lt_pow_succ_log_self (by omega) q
  have h3_le : 3 ^ Nat.log 3 q ≤ q := Nat.pow_log_le_self 3 (by omega)
  have h3_lt : q + 1 ≤ 3 ^ (Nat.log 3 q + 1) := Nat.lt_pow_succ_log_self (by omega) q
  have hE4 : (n : ℝ) / (m : ℝ) ∈ E4 ↔ 2 * 4 ^ Nat.log 4 q ≤ q := by
    constructor
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨j, hj1, hj2⟩
      have hjeq : j = Nat.log 4 q := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpow : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ Nat.log 4 q := by
            exact_mod_cast Nat.pow_le_pow_right (by omega) hlt
          have hle : (4 : ℝ) ^ Nat.log 4 q ≤ (q : ℝ) := by exact_mod_cast h4_le
          linarith
        · have hpow : (4 : ℝ) ^ (Nat.log 4 q + 1) ≤ (4 : ℝ) ^ j := by
            exact_mod_cast Nat.pow_le_pow_right (by omega) hgt
          have hle : (q : ℝ) + 1 ≤ (4 : ℝ) ^ (Nat.log 4 q + 1) := by exact_mod_cast h4_lt
          have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          linarith
      subst hjeq
      have hlt_q1 : ((2 * 4 ^ Nat.log 4 q : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) := by
        push_cast
        exact lt_of_le_of_lt hj1 hx_lt
      have hlt_nat : 2 * 4 ^ Nat.log 4 q < q + 1 := by exact_mod_cast hlt_q1
      omega
    · intro h
      refine Set.mem_iUnion.mpr ⟨Nat.log 4 q, ?_, ?_⟩
      · exact le_trans (by exact_mod_cast h) hx_ge
      · exact lt_of_lt_of_le hx_lt (by exact_mod_cast h4_lt)
  have hE3 : (n : ℝ) / (m : ℝ) ∈ E3 ↔ 2 * 3 ^ Nat.log 3 q ≤ q := by
    constructor
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨b, hb1, hb2⟩
      have hbeq : b = Nat.log 3 q := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpow : (3 : ℝ) ^ (b + 1) ≤ (3 : ℝ) ^ Nat.log 3 q := by
            exact_mod_cast Nat.pow_le_pow_right (by omega) hlt
          have hle : (3 : ℝ) ^ Nat.log 3 q ≤ (q : ℝ) := by exact_mod_cast h3_le
          linarith
        · have hpow : (3 : ℝ) ^ (Nat.log 3 q + 1) ≤ (3 : ℝ) ^ b := by
            exact_mod_cast Nat.pow_le_pow_right (by omega) hgt
          have hle : (q : ℝ) + 1 ≤ (3 : ℝ) ^ (Nat.log 3 q + 1) := by exact_mod_cast h3_lt
          have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
          linarith
      subst hbeq
      have hlt_q1 : ((2 * 3 ^ Nat.log 3 q : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) := by
        push_cast
        exact lt_of_le_of_lt hb1 hx_lt
      have hlt_nat : 2 * 3 ^ Nat.log 3 q < q + 1 := by exact_mod_cast hlt_q1
      omega
    · intro h
      refine Set.mem_iUnion.mpr ⟨Nat.log 3 q, ?_, ?_⟩
      · exact le_trans (by exact_mod_cast h) hx_ge
      · exact lt_of_lt_of_le hx_lt (by exact_mod_cast h3_lt)
  exact and_congr hE4 hE3

private lemma mem_B_div_iff {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    let q := n / m
    let j := Nat.log 4 q
    let bB := Nat.log 3 (q / 10)
    (n : ℝ) / (m : ℝ) ∈ B ↔ 10 ≤ q ∧ 10 * 3 ^ bB ≤ q ∧ q < 12 * 3 ^ bB ∧ 4 * q < 5 * 4 ^ j := by
  intro q j bB
  obtain ⟨hx_ge, hx_lt⟩ := nat_div_bounds (n := n) hm
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have h4_le : 4 ^ j ≤ q := Nat.pow_log_le_self 4 (by omega)
  constructor
  · rintro ⟨hB3, hB4⟩
    rcases Set.mem_iUnion.mp hB3 with ⟨b, hb1, hb2⟩
    rcases Set.mem_iUnion.mp hB4 with ⟨i, hi1, hi2⟩
    have hq10 : 10 ≤ q := by
      have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
      have hlt_r : ((10 : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hlt_nat : 10 < q + 1 := by exact_mod_cast hlt_r
      omega
    have h10_le : 10 * 3 ^ b ≤ q := by
      have hlt_r : ((10 * 3 ^ b : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hlt_nat : 10 * 3 ^ b < q + 1 := by exact_mod_cast hlt_r
      omega
    have h12_gt : q < 12 * 3 ^ b := by
      have hlt_r : (q : ℝ) < ((12 * 3 ^ b : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hlt_r
    have hb_eq : b = bB := by
      have hlo : 3 ^ b ≤ q / 10 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hhi : q / 10 < 3 ^ (b + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by omega), pow_succ]
        omega
      exact ((Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨hlo, hhi⟩).symm
    subst hb_eq
    have hi_eq : i = j := by
      have hlo : 4 ^ i ≤ q := by
        have hlt_r : ((4 ^ i : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hlt_nat : 4 ^ i < q + 1 := by exact_mod_cast hlt_r
        omega
      have hhi : q < 4 ^ (i + 1) := by
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ i := by positivity
        have hlt_r : (q : ℝ) < ((4 ^ (i + 1) : ℕ) : ℝ) := by
          push_cast; rw [pow_succ]; linarith
        exact_mod_cast hlt_r
      exact ((Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨hlo, hhi⟩).symm
    subst hi_eq
    have h4q : 4 * q < 5 * 4 ^ j := by
      have hlt_r : ((4 * q : ℕ) : ℝ) < ((5 * 4 ^ j : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hlt_r
    exact ⟨hq10, h10_le, h12_gt, h4q⟩
  · rintro ⟨hq10, h10_le, h12_gt, h4q⟩
    constructor
    · refine Set.mem_iUnion.mpr ⟨bB, ?_, ?_⟩
      · exact le_trans (by exact_mod_cast h10_le) hx_ge
      · have hq1_le : q + 1 ≤ 12 * 3 ^ bB := h12_gt
        have hq1_r : (q : ℝ) + 1 ≤ 12 * (3 : ℝ) ^ bB := by exact_mod_cast hq1_le
        exact lt_of_lt_of_le hx_lt hq1_r
    · refine Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩
      · exact le_trans (by exact_mod_cast h4_le) hx_ge
      · have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by omega) (by omega : 4 ^ 1 ≤ q)
        have h4j : 4 ^ j = 4 * 4 ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          ring
        have hq_lt : q < 5 * 4 ^ (j - 1) := by omega
        have hq1_le : 4 * (q + 1) ≤ 5 * 4 ^ j := by omega
        have hq1_r : (q : ℝ) + 1 ≤ 5 / 4 * (4 : ℝ) ^ j := by
          have : ((4 * (q + 1) : ℕ) : ℝ) ≤ ((5 * 4 ^ j : ℕ) : ℝ) := by exact_mod_cast hq1_le
          push_cast at this
          linarith
        exact lt_of_lt_of_le hx_lt hq1_r

lemma U_eq_nat_U (n : ℕ) :
    U n =
      ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum fun m =>
        let q := n / m
        let j := Nat.log 4 q
        let b := Nat.log 3 q
        let bB := Nat.log 3 (q / 10)
        1 + j + b + (if 2 * 4 ^ j ≤ q ∧ 2 * 3 ^ b ≤ q then 1 else 0) -
          (if 10 ≤ q ∧ 10 * 3 ^ bB ≤ q ∧ q < 12 * 3 ^ bB ∧ 4 * q < 5 * 4 ^ j then 1 else 0) := by
  unfold U
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hmn : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hx1 : ¬ ((n : ℝ) / (m : ℝ) < 1) := by
    push Not
    rw [le_div_iff₀ (by exact_mod_cast hm1), one_mul]
    exact_mod_cast hmn
  dsimp only
  unfold R
  have hlog4 : ⌊Real.logb 4 ((n : ℝ) / (m : ℝ))⌋₊ = Nat.log 4 (n / m) := by
    simpa using floor_logb_div_eq_nat_log (k := 4) (by omega) hm1 hmn
  have hlog3 : ⌊Real.logb 3 ((n : ℝ) / (m : ℝ))⌋₊ = Nat.log 3 (n / m) := by
    simpa using floor_logb_div_eq_nat_log (k := 3) (by omega) hm1 hmn
  rw [if_neg hx1, hlog4, hlog3]
  have hE := mem_E_div_iff hm1 hmn
  have hB := mem_B_div_iff hm1 hmn
  dsimp only at hE hB
  simp only [hE, hB]


end Erdos1062Grid

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1.H1 := by
  have h := Erdos1062Grid.theorem_1_2
  dsimp only [OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1.H1]
  have hf : ∀ n : ℕ, (Erdos1062Grid.U n : ℝ) / (n : ℝ) =
      ((let U (n : ℕ) : ℕ :=
        ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum fun m =>
          let q := n / m
          let j := Nat.log 4 q
          let b := Nat.log 3 q
          let bB := Nat.log 3 (q / 10)
          1 + j + b + (if 2 * 4 ^ j ≤ q ∧ 2 * 3 ^ b ≤ q then 1 else 0) -
            (if 10 ≤ q ∧ 10 * 3 ^ bB ≤ q ∧ q < 12 * 3 ^ bB ∧ 4 * q < 5 * 4 ^ j then 1 else 0)
        U n) : ℝ) / (n : ℝ) := by
    intro n
    dsimp only
    rw [Erdos1062Grid.U_eq_nat_U n]
  have hphi : ∀ t : ℝ, Erdos1062Grid.φ t =
      (30 * (if t < 3 / 2 then (1 : ℝ) else 0) - 60 * (if 2 ≤ t then (1 : ℝ) else 0) -
        60 * (if 10 / 9 ≤ t ∧ t < 4 / 3 then (1 : ℝ) else 0) +
        48 * (if t < 16 / 15 ∨ 8 / 3 ≤ t then (1 : ℝ) else 0)) := by
    intro t
    unfold Erdos1062Grid.φ
    convert rfl
  have hpsi : ∀ s : ℝ, Erdos1062Grid.ψ s =
      (30 * (if s < 2 then (1 : ℝ) else 0) - 60 * (if 2 ≤ s then (1 : ℝ) else 0) -
        6 * (if 8 / 5 ≤ s ∧ s < 2 then (1 : ℝ) else 0) +
        5 * (if 4 / 3 ≤ s ∧ s < 5 / 3 then (1 : ℝ) else 0)) := by
    intro s
    unfold Erdos1062Grid.ψ
    convert rfl
  refine (h.congr hf).mono_right (le_of_eq ?_)
  refine congrArg nhds ?_
  unfold Erdos1062Grid.c Erdos1062Grid.mantissa
  refine congrArg (· / 180) ?_
  refine congrArg₂ (· + ·) ?_ (tsum_congr fun k => congrArg (· * (3 : ℝ) ^ (-(k : ℤ))) (hpsi _))
  exact congrArg (32 + ·) (tsum_congr fun k => congrArg (· * (4 : ℝ) ^ (-(k : ℤ))) (hphi _))
